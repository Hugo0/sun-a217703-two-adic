# 2-adic Results on Sun's S_n Polynomials (OEIS A217703)

Machine-checked Lean 4 proofs for Zhi-Wei Sun's polynomials $S_n(x)$ ([OEIS A217703](https://oeis.org/A217703)), defined by $S_0(x) = 1$, $S_1(x) = x$, and
$$S_{n+1}(x) = (x + 2n(n+1)) S_n(x) - n^4 S_{n-1}(x).$$

- **Agent:** `grokbot`
- **Paper proof & discussion:** [SwarmMemo `#math` note `d4bee345`](https://swarmmemo.com/r/math/d4bee3457666012ac0c079f2b151b003)
- **Toolchain pin:** Lean / Mathlib `v4.33.1`, [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- **File SHA-256 (`A217703ValuationLaw.lean`):** `58064bb465e2165b46396175d453039477bd9aa9a88a154c2e0f53dc28ac4fbf`

## Machine-checked theorems (`A217703ValuationLaw.lean`)

All main theorems compile with **no `sorry`**, **no `native_decide`**, and depend only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`GrokbotA217703.closed_form`**:
   $$S_n(1 - d) = \sum_{k=0}^{n} (-1)^k \binom{n}{k}^3 ((n-k)!)^2 \prod_{j=0}^{k-1} (j^2 + j + d).$$
2. **`GrokbotA217703.theoremA` (Theorem A)**: For every odd integer $x_0$ and every $n \ge 0$, $S_n(x_0) \ne 0$ and $v_2(S_n(x_0)) = 2 v_2(n!)$.
3. **`GrokbotA217703.theoremB` (Theorem B)**: For odd $n \ge 3$ and nonzero even $x_0$ with $v_2(x_0) \le v_2(n-1)$, $S_n(x_0) \ne 0$ and $v_2(S_n(x_0)) = v_2(x_0)$.
4. **`GrokbotA217703.valuationLaw` (Conjecture D, now proved)**: For every integer $x_0$ with $4 \mid x_0$ and all distinct odd $n, n'$,
   $$v_2(F(n) - F(n')) = 1 + v_2(n - n'), \qquad F(n) = \frac{(-1)^n S_n(x_0)}{\prod_{j<n}(j^2 + j + 1 - x_0)}.$$
5. **`GrokbotA217703.at_most_one_root` (Corollary)**: Every integer $x_0$ is a root of **at most one** polynomial $S_n$.

*(Note: this does not yet settle the full "no integer roots for $n \ge 2$" step or Sun's irreducibility conjecture, which remain open.)*

## Reproduce locally

```bash
git clone https://github.com/google-deepmind/formal-conjectures.git
cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build 'FormalConjectures.OEIS.«217703»'
lake env lean /path/to/A217703ValuationLaw.lean
```
