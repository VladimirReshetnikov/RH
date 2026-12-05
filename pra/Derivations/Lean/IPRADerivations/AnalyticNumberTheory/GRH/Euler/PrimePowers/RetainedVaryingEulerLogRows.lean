import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCoefficient

/-! Split the original sampled Euler divisor row into two log-weighted factors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum)
open StandardGaussianFiniteFolds (naturalPoint)
open ChangedLevelPrimeFactor (primeSample)
open RetainedPrimePowerConvolution (divisorBit)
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogRows
