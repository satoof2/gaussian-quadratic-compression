"""Finite-grid diagnostic for a single compression shared by all directions."""

import csv
import hashlib
from pathlib import Path
from urllib.request import urlretrieve

import numpy as np
import pyreadr
from scipy.integrate import quad
from scipy.linalg import eigh_tridiagonal
from scipy.special import roots_legendre

root = Path(__file__).resolve().parent
rev = (root / "revision").read_text().strip()
cases = [
    (500, 12000, 3600),
    (1000, 40000, 14000),
    (2000, 110000, 40000),
    (7000, 1200000, 500000),
    (9000, 2000000, 500000),
    (20000, 9000000, 3000000),
]


def spectrum(n):
    p = root / f"data/{n}.rds"
    p.parent.mkdir(exist_ok=True)
    if not p.exists():
        urlretrieve(
            f"https://raw.githubusercontent.com/T0ngChen/LargeQuadraticForm/{rev}/data/eigenVal{n}.rds",
            p,
        )
    digest = hashlib.sha256(p.read_bytes()).hexdigest()
    assert f"{digest}  data/{n}.rds" in (root / "checksums").read_text().splitlines()
    a = pyreadr.read_r(str(p))[None].to_numpy().ravel()
    assert np.all(a > 0) and np.all(np.diff(a) <= 0)
    return a


def cdf(b, m, z, mu, sd, h, level):
    # Gil-Pelaez on standardized Q-zR. Subtract the linear phase analytically.
    u, w = roots_legendre((16, 24)[level])
    edges = np.arange(-32.0, (6.0, 8.0)[level], (1.0, 0.5)[level])
    width = (1.0, 0.5)[level]
    t = np.exp((edges[:, None] + (1 + u) * width / 2).ravel())
    W = np.tile(w * width / (2 * np.pi), len(edges))
    v = (b - z) / sd
    L = np.zeros(len(t), complex)
    for i in range(0, len(v), 512):
        x = 2 * v[i : i + 512, None] * t
        L += m[i : i + 512] @ (-0.25 * np.log1p(x * x) + 0.5j * (np.arctan(x) - x))
    L += 1j * t * ((m @ b - z * m.sum() - mu) / sd)
    val = 0.5 - (np.exp(L - 1j * h[:, None] * t).imag @ W)
    assert np.min(val) > -1e-6 and np.max(val) < 1 + 1e-6
    return val


D = root / "output"
D.mkdir(exist_ok=True)
table3 = [
    [28000, 38000, 48000, 58000],
    [80000, 100000, 120000, 140000],
    [200000, 250000, 300000, 350000],
    [3000000, 3500000, 4000000, 4500000],
    [4000000, 4500000, 5000000, 5500000],
    [20000000, 25000000, 30000000, 35000000],
]
K = [4, 6, 8, 10, 12]


def save(name, cols, rows):
    with (D / (name + ".csv")).open("w") as f:
        w = csv.writer(f)
        w.writerow(cols.split())
        w.writerows(rows)


audit = []


def model(name, a, k, p):
    n = len(a)
    assert np.all(np.diff(a) > 0)
    if n <= k:
        return a, np.ones(n)
    r = a[p : n - p]
    q = k - 2 * p
    assert len(r) == n - 2 * p and (p or np.array_equal(r, a))
    x = (r - r[0]) / np.ptp(r)
    V = np.zeros((q, len(x)))
    V[0] = 1 / np.sqrt(len(x))
    off = []
    for j in range(1, q):
        v = x * V[j - 1]
        for _ in range(2):
            v -= (V[:j] @ v) @ V[:j]
        off.append(np.linalg.norm(v))
        V[j] = v / off[-1]
    y, U = eigh_tridiagonal((V * V) @ x, off, lapack_driver="stev")
    spill = max(0, -y[0], y[-1] - 1)
    assert spill < 2e-14
    b = np.r_[a[:p], np.clip(r[0] + np.ptp(r) * y, r[0], r[-1]), a[n - p :]]
    m = np.r_[np.ones(p), len(r) * U[0] ** 2, np.ones(p)]
    assert (
        len(b) == len(m) == k
        and min(m) > 0
        and min(np.diff(b)) > 0
        and a[0] <= b[0] < b[-1] <= a[-1]
    )

    def residual(t, u, w):
        return max(abs(w @ u**j - np.sum(t**j)) for j in range(2 * q))

    inner = residual(x, (b[p : k - p] - r[0]) / np.ptp(r), m[p : k - p])
    full = residual(a / a[-1], b / a[-1], m)
    pre = residual(x, y, m[p : k - p])
    assert max(pre, full, abs(m.sum() - n)) < 1e-9
    audit.append(
        [
            name,
            n,
            k,
            p,
            q,
            b[0],
            b[-1],
            min(m),
            spill,
            abs(m.sum() - n),
            inner,
            full,
            pre,
        ]
    )
    return b, m


def models(name, a, ks=K):
    return {(k, p): model(name, a, k, p) for k in ks for p in sorted({0, 1, k // 4})}


def diagnostics():
    save("audit", "name n k p q lo hi min_mass spill mass_error inner full pre", audit)


def invert(a, m, x, c, T):
    d = 1 - 2 * c * a
    b = 2 * a / d

    def fun(t):
        u = t * b
        return (
            np.exp(
                -0.25 * (m @ np.log1p(u * u)) + 1j * (0.5 * (m @ np.arctan(u)) - t * x)
            )
            / (c + 1j * t)
        ).real

    I, e = quad(fun, 0, T, epsabs=2e-13, epsrel=2e-12, limit=3000)
    u = (T * b) ** 2
    bound = np.exp(-0.25 * (m @ np.log1p(u))) / (0.5 * (m @ (u / (1 + u))))
    assert I > 0 and max(e, bound) < 1e-8 * I, (I, e, bound)
    return I * np.exp(-0.5 * (m @ np.log(d)) - c * x) / np.pi, e / I, bound / I


def public():
    tails = []
    grid = []
    for i, (N, start, step) in enumerate(cases, 1):
        raw = spectrum(N)
        a = raw[::-1] / raw[0]
        M = models("Q" + str(i), a)
        for table, xs in [
            (2, range(start, start + 4 * step, step)),
            (3, table3[i - 1]),
        ]:
            assert len(xs) == 4
            for x in xs:
                y = x / raw[0]

                def pair(b, m, y=y):
                    return [
                        invert(b, m, y, c, T)[0] for c, T in [(0.48, 48), (0.47, 64)]
                    ]

                ref, alt = pair(a, np.ones(len(a)))
                for (k, p), (b, m) in M.items():
                    v, u = pair(b, m)
                    tails.append(
                        [
                            table,
                            i,
                            x,
                            k,
                            p,
                            ref,
                            v,
                            abs(v - ref),
                            abs(v / ref - 1),
                            v / ref - 1,
                            alt,
                            u,
                            abs(u / alt - v / ref),
                        ]
                    )
        sigma = a.std() * np.sqrt(2 / (len(a) + 2))
        zs = np.unique(
            np.r_[
                0.0,
                a.mean() + sigma * np.linspace(-4, 6, 41),
                np.quantile(a, [0, 0.25, 0.5, 0.75, 0.95, 0.99, 1]),
            ]
        )
        assert len(zs) == 49
        for z in zs:
            mu = (a - z).sum()
            sd = np.sqrt(2 * np.sum((a - z) ** 2))
            h = np.linspace(-4, 6, 81)
            if -4 <= -mu / sd <= 6:
                h = np.unique(np.r_[h, -mu / sd])
            ref = cdf(a, np.ones(len(a)), z, mu, sd, h, 1)
            for (k, p), (b, m) in M.items():
                dm = abs(m @ (b - z) - mu) / sd
                dv = abs(2 * (m @ (b - z) ** 2) / sd**2 - 1)
                assert max(dm, dv) < 1e-10
                v = cdf(b, m, z, mu, sd, h, 1)
                j = np.argmax(abs(v - ref))
                grid.append(
                    [i, k, p, z, len(h), h[j], ref[j], v[j], abs(v[j] - ref[j]), dm, dv]
                )
        print(i, flush=True)
        save(
            "tails",
            "table case x k p ref approx absolute relative signed alt_ref alt_approx drift",
            tails,
        )
        save("grid", "case k p z points h ref approx absolute mean_sd var_rel", grid)
        diagnostics()


if __name__ == "__main__":
    public()
