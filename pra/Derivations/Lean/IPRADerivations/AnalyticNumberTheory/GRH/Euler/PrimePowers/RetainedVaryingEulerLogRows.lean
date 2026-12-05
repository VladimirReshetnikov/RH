import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCoefficient

/-! Split the original sampled Euler divisor row into two log-weighted factors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum)
open StandardGaussianFiniteFolds (naturalPoint)
open ChangedLevelPrimeFactor (primeSample)
open RetainedPrimePowerConvolution (divisorBit)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorCases (divisor_orE)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open NonprincipalExponentCoefficient (subst_naturalPoint)
open RetainedVaryingEulerCoefficient (convRow eulerTerm conv_row_as_euler_product)
open RawCharacterLogProductPowers (fold weightedBody weightedData weighted_fold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The positive divisor row retains the literal mask after distributing
the log-order weighting between the Euler and Dirichlet factors. -/
theorem split_divisor_row (q o c l K p a b u v den m d k : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] le one (quo m d)) :
    let e := quo m d
    let A := eulerTerm q o c l K p a b u v den d
    let B := primeSample q o c K p e a b u v den
    Γ ⊢[PRAAx] qmul (fold l d e k) (convRow q o c l K p a b u v den m d) ≐
      qmul (naturalPoint (divisorBit m d)) (sum weightedBody (succ k) (weightedData l d e k A B)) := by
  intro e A B
  let P := fold l d e k
  let M := naturalPoint (divisorBit m d)
  have ordered : Γ ⊢[PRAAx] qmul P (qmul M (qmul A B)) ≐ qmul M (qmul P (qmul A B)) :=
    (qmul_associative P M (qmul A B)).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative P M) (.eqRefl _)).eqTrans (qmul_associative M P (qmul A B)))
  have original := conv_row_as_euler_product (Γ := Γ) q o c l K p a b u v den m d
  exact (qmul_congr (.eqRefl P) original).eqTrans
    (ordered.eqTrans (qmul_congr (.eqRefl M) (weighted_fold l d e k A B hd he).eqSymm))

/-- The same exact split holds for the original full divisor range. The
mask makes both sides zero on every inactive row, including index zero. -/
theorem split_masked_row (q o c l K p a b u v den m d k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) :
    let e := quo m d
    let A := eulerTerm q o c l K p a b u v den d
    let B := primeSample q o c K p e a b u v den
    Γ ⊢[PRAAx] qmul (fold l d e k) (convRow q o c l K p a b u v den m d) ≐
      qmul (naturalPoint (divisorBit m d)) (sum weightedBody (succ k) (weightedData l d e k A B)) := by
  intro e A B
  refine divisor_orE (d := d) (N := m) ?_ ?_
  · let Δ := (divisorBit m d ≐ zero) :: Γ
    have bit : Δ ⊢[PRAAx] divisorBit m d ≐ zero := Prf.hyp0
    have mask : Δ ⊢[PRAAx] naturalPoint (divisorBit m d) ≐ naturalPoint zero := by
      ipra_congr (naturalPoint (var 0) : PTm 1) with [bit] using [subst_naturalPoint]
    have original := (conv_row_as_euler_product (Γ := Δ) q o c l K p a b u v den m d).eqTrans
      ((qmul_congr mask (.eqRefl _)).eqTrans (qmul_zero_left _))
    exact ((qmul_congr (.eqRefl _) original).eqTrans (qmul_zero_right _)).eqTrans
      ((qmul_congr mask (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm
  · let Δ := (rem m d ≐ zero) :: (d ≐ succ (pred d)) :: Γ
    have hd : Δ ⊢[PRAAx] d ≐ succ (pred d) := Prf.hyp1
    have hd₁ := Common.one_le_of_pos hd
    have hle := dvd_le' hd Prf.hyp0 (Common.pos_of_one_le hm.wk.wk)
    exact split_divisor_row q o c l K p a b u v den m d k hd₁
      (AnalyticNumberTheory.BlockCross.one_le_quo hd₁ hle)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogRows
