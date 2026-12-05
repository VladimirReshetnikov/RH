import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerFactorProduct

/-! Extend the finite reciprocal-product bound to rational samples in
the closed unit disk. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerDiskFactor

open_ipra
open NonrealEulerFactorProduct (factorDefect factor_product_nonnegative)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private def fourth (a : ZT n) : ZT n := (a*a)*(a*a)

private theorem fourth_eval (a : ZT n) : ZT.toZ Γ (fourth a) = (ZT.toZ Γ a)^4 := by
  simp only [fourth,ZT.toZ_mul]
  ring

private theorem powers_mono {a b A B : Groth (Q Γ)}
    (ha : Nonneg Γ a) (hb : Nonneg Γ b)
    (hA : Nonneg Γ (A-a)) (hB : Nonneg Γ (B-b)) :
    Nonneg Γ (A^4*B-a^4*b) := by
  have pa : Nonneg Γ A := by
    rw [show A = (A-a)+a by ring]
    exact nn_add hA ha
  have pb : Nonneg Γ B := by
    rw [show B = (B-b)+b by ring]
    exact nn_add hB hb
  rw [show A^4*B-a^4*b = (A-a)*(A+a)*(A^2+a^2)*B+a^4*(B-b) by ring]
  exact nn_add (nn_mul (nn_mul (nn_mul hA (nn_add pa ha))
    (nn_add (nn_pow pa 2) (nn_pow ha 2))) pb) (nn_mul (nn_pow ha 4) hB)

private def roundFirst (T V U W : PTm n) : ZT n :=
  let D := ZT.ofNat (T+V)
  let L := ZT.ofNat (U+W)
  let X := ZT.ofNat U-ZT.ofNat W
  let t := ZT.ofNat T
  L*(L*(D*D+t*t)-ZT.ofNat two*t*D*X)

private def roundSecond (T V U W : PTm n) : ZT n :=
  let D := ZT.ofNat (T+V)
  let L := ZT.ofNat (U+W)
  let X := ZT.ofNat U-ZT.ofNat W
  let Y := ZT.ofNat two*X*X-L*L
  let t := ZT.ofNat T
  L*L*(L*L*(D*D+t*t)-ZT.ofNat two*t*D*Y)

/-- The first cleared norm has denominator (T+V)²(U+W)².
N is the numerator of the squared Gaussian norm at denominator (U+W)². -/
def firstFactor (T V U W N : PTm n) : ZT n :=
  let DL := ZT.ofNat ((T+V)*(U+W))
  let X := ZT.ofNat U-ZT.ofNat W
  let t := ZT.ofNat T
  DL*DL+t*t*ZT.ofNat N-ZT.ofNat two*t*DL*X

/-- The second cleared norm is for the exact square of the same sample. -/
def secondFactor (T V U W N : PTm n) : ZT n :=
  let DL2 := ZT.ofNat ((T+V)*((U+W)*(U+W)))
  let X := ZT.ofNat U-ZT.ofNat W
  let NN := ZT.ofNat N
  let t := ZT.ofNat T
  DL2*DL2+t*t*NN*NN-ZT.ofNat two*t*DL2*(ZT.ofNat two*X*X-NN)

private def lhs (T V U W : PTm n) : ZT n :=
  let D := ZT.ofNat (T+V)
  let L := ZT.ofNat (U+W)
  fourth (fourth D)*(fourth L*fourth L*fourth L)

private def rhs (V : PTm n) (a b : ZT n) : ZT n :=
  let v := ZT.ofNat V
  (fourth v*v*v)*fourth a*b

private theorem defect (T V U W : PTm n) :
    ZT.toZ Γ (lhs T V U W) - ZT.toZ Γ (rhs V (roundFirst T V U W) (roundSecond T V U W)) =
      𝔞(U+W)^6 * ZT.toZ Γ (factorDefect T V U W) := by
  simp only [lhs,rhs,roundFirst,roundSecond,factorDefect,fourth_eval,
    ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
  generalize 𝔞(T+V) = d
  generalize 𝔞(U+W) = ell
  generalize 𝔞(U)-𝔞(W) = x
  ipra_simps
  ring

/-- The unit-circle certificate also applies to a Gaussian sample in the
closed disk, with its exact square in the second factor. -/
theorem disk_factor_nonnegative (T V U W N : PTm n)
    (hN : Γ ⊢[PRAAx] le N ((U+W)*(U+W)))
    (hA : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (firstFactor T V U W N))
    (hB : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (secondFactor T V U W N)) :
    Γ ⊢[PRAAx] zle (rhs V (firstFactor T V U W N) (secondFactor T V U W N)) (lhs T V U W) := by
  let A := ZT.toZ Γ (roundFirst T V U W)
  let B := ZT.toZ Γ (roundSecond T V U W)
  let a := ZT.toZ Γ (firstFactor T V U W N)
  let b := ZT.toZ Γ (secondFactor T V U W N)
  have firstSlack : A-a = 𝔞(T)^2*sl hN := by
    dsimp [A,a,roundFirst,firstFactor,sl_def]
    simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
    ipra_simps
    ring
  have secondSlack : B-b =
      (2*𝔞(T)*𝔞(T+V)*𝔞(U+W)^2+𝔞(T)^2*(𝔞(U+W)^2+𝔞(N)))*sl hN := by
    dsimp [B,b,roundSecond,secondFactor,sl_def]
    simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
    ipra_simps
    ring
  have ha : Nonneg Γ a := nn_zle0 hA
  have hb : Nonneg Γ b := nn_zle0 hB
  have hA' : Nonneg Γ (A-a) := by
    rw [firstSlack]
    exact nn_mul (nn_pow (nn_term _) 2) (nn_sl hN)
  have hB' : Nonneg Γ (B-b) := by
    rw [secondSlack]
    exact nn_mul
      (nn_add (nn_mul (nn_mul (nn_mul (by znn) (nn_term _)) (nn_term _)) (nn_pow (nn_term _) 2))
        (nn_mul (nn_pow (nn_term _) 2) (nn_add (nn_pow (nn_term _) 2) (nn_term _))))
      (nn_sl hN)
  have circle := factor_product_nonnegative (Γ := Γ) T V U W
  refine zle_of_comb (𝔞(U+W)^6*ZT.toZ Γ (factorDefect T V U W)
    +𝔞(V)^6*(A^4*B-a^4*b)) ?_
    (nn_add (nn_mul (nn_pow (nn_term _) 6) (nn_zle0 circle))
      (nn_mul (nn_pow (nn_term _) 6) (powers_mono ha hb hA' hB')))
  rw [← defect]
  simp only [rhs,fourth_eval,ZT.toZ_mul,ZT.toZ_ofNat]
  change _-(𝔞(V)^4*𝔞(V)*𝔞(V))*a^4*b =
    _-(𝔞(V)^4*𝔞(V)*𝔞(V))*A^4*B+𝔞(V)^6*(A^4*B-a^4*b)
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerDiskFactor
