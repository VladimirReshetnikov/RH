import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalCutoffCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFractionalHarmonicLog

/-! The actual fractional centered remainder is at most the actual
ordinary ceiling remainder plus one reciprocal cutoff on the same
harmonic mesh, original coefficients, and signed stored center. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFractionalCenteredBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open CenteredGeometricPrimeModelGuard (totient_positive)
open LogisticName (monus_scale)
open PrimeRemainderFractionalHarmonicLog (fractionalLog fractional_log_against_ceiling)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData logNum remainderDen remainderPos remainderNeg smoothedNumerator)
open PrimeRemainderRationalCutoffCeiling (smoothing_against_ceiling)
open PrimeRemainderRationalCutoffMonotonicity (numerator)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fractionalDen (data : SmoothingData) (a x : PTm n) : PTm n :=
  phi (scalarAt data.modulus x)*a*fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)

def fractionalPos (data : SmoothingData) (a b k x cneg : PTm n) : PTm n :=
  phi (scalarAt data.modulus x)*
    (numerator (arithmeticCoefficient data) (succ k) a b x+a*fact (scalarAt data.cutoff x)*cneg)

def fractionalNeg (data : SmoothingData) (a b m x cpos : PTm n) : PTm n :=
  a*fact (scalarAt data.cutoff x)*
    (fractionalLog a b m (fact (scalarAt data.horizon x))+phi (scalarAt data.modulus x)*cpos)

/-- Read the two actual centered integer numerators and their denominator. -/
theorem integer_readback (data : SmoothingData) (b m k x cneg cpos : PTm n)
    (mesh : Γ ⊢[PRAAx] scalarAt data.mesh x ≐ b*m) :
    let y := pairT k x
    let g := atCutoff data
    let h := phi (scalarAt data.modulus x)
    let F := fact (scalarAt data.horizon x)
    let V := k*fact k
    let L := logNum (b*m) F k
    Γ ⊢[PRAAx] (remainderDen g y ≐ h*V*F) ⋏
      (remainderPos g y cneg ≐ h*(smoothedNumerator g y+V*cneg)) ⋏
      (remainderNeg g y cpos ≐ V*(L+h*cpos)) := by
  intro y g h F V L
  have nRead := at_cutoff_value (Γ := Γ) data k x
  have qRead := at_cutoff_field (Γ := Γ) data.modulus k x
  have pRead := congrAp2 (sumF totBody) qRead qRead
  have meshRead := (at_cutoff_field data.mesh k x).eqTrans mesh
  have factRead := congrAp2 factF (at_cutoff_field (Γ := Γ) data.horizon k x) (.eqRefl zero)
  have vRead := congrMul nRead (congrAp2 factF nRead (.eqRefl zero))
  have logRead : Γ ⊢[PRAAx] logNum (scalarAt g.mesh y) (fact (scalarAt g.horizon y)) (scalarAt g.cutoff y) ≐ L := by
    change Γ ⊢[PRAAx] logNum (scalarAt (atCutoff data).mesh (pairT k x))
      (fact (scalarAt (atCutoff data).horizon (pairT k x))) (scalarAt (atCutoff data).cutoff (pairT k x)) ≐
      logNum (b*m) (fact (scalarAt data.horizon x)) k
    unfold logNum
    exact congrMonus (congrAp2 (sumF hB) (congrMul meshRead nRead) factRead)
      (congrAp2 (sumF hB) meshRead factRead)
  have d : Γ ⊢[PRAAx] remainderDen g y ≐ h*V*F := by
    unfold remainderDen
    have t := congrMul (congrMul (congrMul pRead nRead) (congrAp2 factF nRead (.eqRefl zero))) factRead
    exact t.eqTrans (by dsimp only [V]; ipra_ring)
  have p : Γ ⊢[PRAAx] remainderPos g y cneg ≐ h*(smoothedNumerator g y+V*cneg) :=
    congrMul pRead (congrAdd (.eqRefl _) (congrMul vRead (.eqRefl _)))
  have u : Γ ⊢[PRAAx] remainderNeg g y cpos ≐ V*(L+h*cpos) :=
    congrMul vRead (congrAdd logRead (congrMul pRead (.eqRefl _)))
  exact .andI d (.andI p u)

private theorem positive_parts (P N p q D B C : PTm n)
    (h : Γ ⊢[PRAAx] le (D*P+B*q) (D*N+B*p+C)) :
    Γ ⊢[PRAAx] le (D*monus P N) (B*monus p q+C) := by
  let t := monus p q
  have expand := mul_le_mul_left B (Common.le_add_monus (Γ := Γ) p q)
  have right := le_trans h (add_le_add_right C (add_le_add_left (D*N) expand))
  have cancel : Γ ⊢[PRAAx] le (D*P) (D*N+(B*t+C)) :=
    le_of_add_le_add_right (le_congr (.eqRefl _) (by ipra_ring) right)
  exact le_congr (monus_scale P N D) (.eqRefl _) (Order.monus_le_of_le_add cancel)

private theorem compare_centered (a b X V F h P p l L cneg cpos : PTm n)
    (positive : Γ ⊢[PRAAx] le one h) (prime : Γ ⊢[PRAAx] le (V*P) ((a*X)*p))
    (log : Γ ⊢[PRAAx] le (a*L) (a*l+b*F)) :
    let U := a*X
    let D := h*V*F
    let B := h*U*F
    let P₁ := h*(P+U*cneg)
    let N₁ := U*(l+h*cpos)
    let P₂ := h*(p+V*cneg)
    let N₂ := V*(L+h*cpos)
    Γ ⊢[PRAAx] le (monus P₁ N₁*(D*a)) (B*(monus P₂ N₂*a+b*D)) := by
  intro U D B P₁ N₁ P₂ N₂
  let C := b*h*X*F*D
  let bothCenters := h*h*F*(U*V*(cneg+cpos))
  have first := mul_le_mul_left (h*h*F) prime
  have coarse : Γ ⊢[PRAAx] le (b*F) (h*(b*F)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (b*F) positive)
  have second := mul_le_mul_left (h*F*X*V) (le_trans log (add_le_add_left (a*l) coarse))
  have total := add_le_add_right bothCenters (add_le_add₂ first second)
  have aligned : Γ ⊢[PRAAx] le (D*P₁+B*N₂) (D*N₁+B*P₂+C) :=
    le_congr (by dsimp only [D,B,P₁,N₂,U,bothCenters]; ipra_ring)
      (by dsimp only [D,B,N₁,P₂,U,C,bothCenters]; ipra_ring) total
  have clipped := positive_parts P₁ N₁ P₂ N₂ D B C aligned
  exact le_congr (by ipra_ring) (by dsimp only [C,B,U]; ipra_ring) (mul_le_mul_left a clipped)

/-- The exact original centered remainder at a rational cutoff is
bounded by the original centered ceiling sample plus `b/a`. This is
stated in the cleared form consumed by the near power envelope. -/
theorem fractional_remainder_against_ceiling (data : SmoothingData) (a b m k x cneg cpos : PTm n)
    (mesh : Γ ⊢[PRAAx] scalarAt data.mesh x ≐ b*m)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] le b a)
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.modulus x))
    (hCut : Γ ⊢[PRAAx] le a (k*b)) (hGap : Γ ⊢[PRAAx] le (k*b) (a+b))
    (hK : Γ ⊢[PRAAx] le k (scalarAt data.cutoff x)) :
    let y := pairT k x
    let g := atCutoff data
    let D := remainderDen g y
    let E := monus (remainderPos g y cneg) (remainderNeg g y cpos)
    let R := monus (fractionalPos data a b k x cneg) (fractionalNeg data a b m x cpos)
    Γ ⊢[PRAAx] le (R*(D*a)) (fractionalDen data a x*(E*a+b*D)) := by
  intro y g D E R
  let h := phi (scalarAt data.modulus x)
  let X := fact (scalarAt data.cutoff x)
  let F := fact (scalarAt data.horizon x)
  let V := k*fact k
  let P := numerator (arithmeticCoefficient data) (succ k) a b x
  let p := smoothedNumerator g y
  let l := fractionalLog a b m F
  let L := logNum (b*m) F k
  have prime := smoothing_against_ceiling data a b k x hK hCut
  have log := fractional_log_against_ceiling a b m F k hm ha hCut hGap
  have read := integer_readback data b m k x cneg cpos mesh
  have d : Γ ⊢[PRAAx] D ≐ h*V*F := read.andE₁
  have e : Γ ⊢[PRAAx] E ≐ monus (h*(p+V*cneg)) (V*(L+h*cpos)) :=
    congrMonus read.andE₂.andE₁ read.andE₂.andE₂
  have bound := compare_centered a b X V F h P p l L cneg cpos (totient_positive _ hq) prime log
  have den : Γ ⊢[PRAAx] h*(a*X)*F ≐ fractionalDen data a x := by unfold fractionalDen; dsimp only [h,X,F]; ipra_ring
  have pos : Γ ⊢[PRAAx] h*(P+(a*X)*cneg) ≐ fractionalPos data a b k x cneg := .eqRefl _
  have neg : Γ ⊢[PRAAx] (a*X)*(l+h*cpos) ≐ fractionalNeg data a b m x cpos := .eqRefl _
  exact le_congr (congrMul (congrMonus pos neg) (congrMul d.eqSymm (.eqRefl _)))
    (congrMul den (congrAdd (congrMul e.eqSymm (.eqRefl _)) (congrMul (.eqRefl _) d.eqSymm))) bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFractionalCenteredBound
