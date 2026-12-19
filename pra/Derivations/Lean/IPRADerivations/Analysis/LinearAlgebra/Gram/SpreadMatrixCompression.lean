import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectionDifference

/-! Orthogonal compression on both sides cannot increase the squared
Frobenius norm. The difference is a sum of squares over the rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixCompression

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadMatrixTrace (same chain pre post flip trace_eq assoc star)
open SpreadOrthogonalProjector (adjoint)
open SpreadProjectionPairing (orthogonal pairing left right difference gap gap_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def energy (A M N : PTm n) := pairing A A M N

def project (P A Q M N : PTm n) := rightMap (rightMap P A M M N) Q M N N

ipra_subst energy [SpreadProjectionPairing.subst_pairing]
ipra_subst project

theorem energy_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] same A B M N) :
    Γ ⊢[PRAAx] energy A M N ≐ energy B M N :=
  trace_eq (chain (post A N (star h)) (pre (adjoint B M N) N h))

theorem self_adjoint (P Q A B M N : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q N) :
    Γ ⊢[PRAAx] pairing (project P A Q M N) B M N ≐ pairing A (project P B Q M N) M N :=
  (right Q _ B M N hq).eqTrans ((left P A _ M N hp).eqTrans
    (trace_eq (pre (adjoint A M N) N (flip (assoc _ _ _ _ _ _ _)))))

theorem fixed (P Q A M N : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q N) :
    let B := project P A Q M N
    Γ ⊢[PRAAx] same (project P B Q M N) B M N := by
  intro B
  let C := rightMap P A M M N
  have l := chain (flip (assoc P C Q M M N N))
    (post Q N (chain (flip (assoc P P A M M M N)) (post A N hp.andE₂)))
  have r := chain (assoc C Q Q M N N N) (pre C M hq.andE₂)
  exact chain (post Q N l) r

theorem contraction (P Q A M N : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q N) :
    Γ ⊢[PRAAx] positive (qsub (energy A M N) (energy (project P A Q M N) M N)) := by
  let B := project P A Q M N
  have e : Γ ⊢[PRAAx] pairing B B M N ≐ pairing A B M N :=
    (self_adjoint P Q A B M N hp hq).eqTrans
      (trace_eq (pre (adjoint A M N) N (fixed P Q A M N hp hq)))
  have f : Γ ⊢[PRAAx] pairing B A M N ≐ pairing B B M N :=
    (self_adjoint P Q A A M N hp hq).eqTrans e.eqSymm
  refine positive_congr (Prf.eqTrans ?_ (gap_cancel (pairing A A M N) (pairing B B M N)))
    (difference A B M N)
  unfold gap
  exact qsub_congr (.eqRefl _) (qadd_congr e.eqSymm f)

#print axioms contraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixCompression
