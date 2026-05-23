# Math 199 — Lean Formalization: Chebyshev and Prime-Counting Bounds

Independent study project (Math 199, UCLA) focused on learning Lean 4 and
contributing to the formal proof of the Prime Number Theorem.

The contributions are Lean 4 proofs of analytical bounds used in the
formalization of the PNT, including Chebyshev U-function bounds and
Trudgian 2016 error estimates for the prime-counting function.

This work is part of the broader formalization effort in
[AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
a collaborative Lean 4 project.

---

## Repository contents

```
├── chebyshev-bounds.lean        # Lean 4 proofs of U-function bounds (lemmas 1-7)
├── fix-definition.lean          # Definition of eps_0(x) from Trudgian (2016)
├── pi-bound-3.lean              # Bound on Etheta(x) for x in [e^58, e^1169]
├── nng4-progress.json           # Natural Number Game progress (Lean 4 learning record)
├── Lean_project__Math_199_.pdf  # Project report
├── How_to_learn_Lean.pdf        # Notes on learning Lean 4
└── README.md
```

---

## Mathematical content

**`chebyshev-bounds.lean`** proves:
- Decomposition and bound of the error term e(x) = T(x) - (x log x - x + 1)
- Expansion of U(x) via T(x/m)
- Cancellation of the linear term: sum nu(m)(x/m) = 0
- Total weight sum nu(m) = -1
- Main result: |U(x) - ax| <= 5 log x - 5 for x >= 30

**`fix-definition.lean`** defines eps_0(x) following Trudgian (2016).

**`pi-bound-3.lean`** proves:
  E_theta(x) <= sqrt(8/17pi) * (log x / 6.455)^(1/4) * exp(-sqrt(log x / 6.455))
  for x in [e^58, e^1169]

---

## Context

Developed under the Math 199 undergrad directed research programme at UCLA (2025-2026),
supervised by Prof. Terence Tao.
The proofs follow the blueprint structure of the PrimeNumberTheoremAnd project
(AlexKontorovich/PrimeNumberTheoremAnd).

---

## Reference

- Trudgian, T. (2016). Updating the error term in the prime number theorem.
  The Ramanujan Journal, 39(2), 225-234.

---

## Author

Adrian Ruiz Doblas - UCLA, 2025-2026