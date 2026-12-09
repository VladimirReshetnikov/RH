import IPRADerivations.Core.IntCertificates

/-! The local 3, 4, 1 Euler product inequality as an integer polynomial certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerFactorProduct

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- Clear denominators in the defect of the local product
`(1-r)^6 |1-rz|^8 |1-rz²|² ≤ 1`, for `r=T/(T+V)` and the unit-circle
real coordinate `Re z=(U-W)/(U+W)`. -/
def factorDefect (T V U W : PTm n) : ZT n :=
  let D := ZT.ofNat (T+V)
  let L := ZT.ofNat (U+W)
  let X := ZT.ofNat U-ZT.ofNat W
  let t := ZT.ofNat T
  let v := ZT.ofNat V
  let Y := ZT.ofNat two*X*X-L*L
  let C := D*D+t*t
  let A := L*C-ZT.ofNat two*t*D*X
  let B := L*L*C-ZT.ofNat two*t*D*Y
  let d2 := D*D
  let d4 := d2*d2
  let d8 := d4*d4
  let l2 := L*L
  let a2 := A*A
  let v2 := v*v
  (d8*d8)*(l2*l2*l2)-(v2*v2*v2)*(a2*a2)*B

private def naturalPower (x : PTm n) : ℕ → PTm n
  | 0 => one
  | k + 1 => x*naturalPower x k

private theorem naturalPower_eval (x : PTm n) (k : ℕ) :
    𝔞(naturalPower x k) = (𝔞(x))^k := by
  induction k with
  | zero =>
    simp only [naturalPower,pow_zero]
    ipra_simps
    ring
  | succ k ih =>
    rw [naturalPower,Q.mk_mul,map_mul,ih,pow_succ]
    ring

/-- Each entry gives the exponents of T and U, followed by the coefficient.
The corresponding powers of V and W complete the degrees 16 and 6. -/
private def coefficients : List (ℕ × ℕ × ℕ) := [
  (1, 2, 16), (1, 3, 64), (1, 4, 96), (1, 5, 64), (1, 6, 16),
  (2, 2, 224), (2, 3, 992), (2, 4, 1304), (2, 5, 688), (2, 6, 120),
  (3, 2, 1760), (3, 3, 7104), (3, 4, 7696), (3, 5, 3360), (3, 6, 560),
  (4, 0, 80), (4, 2, 9464), (4, 3, 29872), (4, 4, 26948), (4, 5, 10920),
  (4, 6, 1820), (5, 0, 960), (5, 2, 34976), (5, 3, 81984), (5, 4, 65520),
  (5, 5, 26208), (5, 6, 4368), (6, 0, 5024), (6, 2, 88976), (6, 3, 158368),
  (6, 4, 120120), (6, 5, 48048), (6, 6, 8008), (7, 0, 10416), (7, 1, 9248),
  (7, 2, 154192), (7, 3, 228800), (7, 4, 171600), (7, 5, 68640), (7, 6, 11440),
  (8, 0, 12614), (8, 1, 31652), (8, 2, 188698), (8, 3, 257400), (8, 4, 193050),
  (8, 5, 77220), (8, 6, 12870), (9, 0, 11440), (9, 1, 48160), (9, 2, 171600),
  (9, 3, 228800), (9, 4, 171600), (9, 5, 68640), (9, 6, 11440), (10, 0, 8008),
  (10, 1, 43952), (10, 2, 120120), (10, 3, 160160), (10, 4, 120120), (10, 5, 48048),
  (10, 6, 8008), (11, 0, 4368), (11, 1, 26208), (11, 2, 65520), (11, 3, 87360),
  (11, 4, 65520), (11, 5, 26208), (11, 6, 4368), (12, 0, 1820), (12, 1, 10920),
  (12, 2, 27300), (12, 3, 36400), (12, 4, 27300), (12, 5, 10920), (12, 6, 1820),
  (13, 0, 560), (13, 1, 3360), (13, 2, 8400), (13, 3, 11200), (13, 4, 8400),
  (13, 5, 3360), (13, 6, 560), (14, 0, 120), (14, 1, 720), (14, 2, 1800),
  (14, 3, 2400), (14, 4, 1800), (14, 5, 720), (14, 6, 120), (15, 0, 16),
  (15, 1, 96), (15, 2, 240), (15, 3, 320), (15, 4, 240), (15, 5, 96),
  (15, 6, 16), (16, 0, 1), (16, 1, 6), (16, 2, 15), (16, 3, 20),
  (16, 4, 15), (16, 5, 6), (16, 6, 1)]

private def positivePart (T V U W : PTm n) : PTm n :=
  coefficients.foldr (fun (i,j,c) total =>
    num c*naturalPower T i*naturalPower V (16-i)*naturalPower U j*naturalPower W (6-j)+total) zero

private def squareFactor (T V W : PTm n) : PTm n :=
  naturalPower W 4*(
    num 8*naturalPower T 2*naturalPower V 14
    +num 112*naturalPower T 3*naturalPower V 13
    +num 620*naturalPower T 4*naturalPower V 12
    +num 1616*naturalPower T 5*naturalPower V 11
    +num 1192*naturalPower T 6*naturalPower V 10)

/-- Every local factor satisfies the required product inequality. The
five negative mixed coefficients combine with adjacent coefficients
into a natural multiple of the square of U-W. -/
theorem factor_product_nonnegative (T V U W : PTm n) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (factorDefect T V U W) := by
  let diff : ZT n := ZT.ofNat U-ZT.ofNat W
  refine zle_of_comb (𝔞(positivePart T V U W)+𝔞(squareFactor T V W)*(ZT.toZ Γ diff)^2) ?_
    (nn_add (nn_term _) (nn_mul (nn_term _) (nn_zsq diff)))
  simp only [factorDefect,diff,positivePart,squareFactor,coefficients,List.foldr_cons,List.foldr_nil,
    Q.mk_add,map_add,Q.mk_mul,map_mul,naturalPower_eval,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerFactorProduct
