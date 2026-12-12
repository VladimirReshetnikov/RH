import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramCompression

/-! The squared norms of the reference correlations are of positive
type. Their Gram vectors are the row Gram matrices of the translates.
This argument works over Gaussian rationals with rectangular tables. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveType

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalConjugation (point_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadMatrixTrace (same row chain pre post flip trace_eq assoc reverse_product cyclic)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at involution)
open SpreadProjectionPairing (pairing)
open SpreadMatrixCompression (energy subst_energy energy_eq rowGram subst_rowGram row_star)
open SpreadTranslatedTable (translate subst_translate)
open SpreadTranslatedUnitary (action step subst_step moved carries permutes subst_carries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def crossGram (A B L d : PTm n) := rightMap (adjoint A L d) B d L d

def vector (T : PTm 3) (L d g y : PTm n) := rowGram (translate T L d g y) L d

def weight (T : PTm 3) (L d g y : PTm n) :=
  energy (crossGram (translate T L d zero y) (translate T L d g y) L d) d d

ipra_subst crossGram
ipra_subst vector
ipra_subst weight

theorem cross_star (A B L d : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (crossGram A B L d) d d) (crossGram B A L d) d d := by
  refine chain (reverse_product (adjoint A L d) B d L d) ?_
  unfold same
  ipra_enter [hi] using [subst_adjoint,subst_rightMap,subst_crossGram]
  unfold row
  ipra_enter [hj] with [hi] using [subst_adjoint,subst_rightMap,subst_crossGram]
  let Y := Syn.shift (Syn.shift A)
  let Z := Syn.shift (Syn.shift B)
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell (adjoint Z _ _) Y _ _ _ _ _ hi hj).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hj] using [subst_scalarData,subst_adjoint]
  have e := (adjoint_at (adjoint (Syn.shift Y) _ _) _ _ _ _ hj ht).eqTrans
    ((point_congr (adjoint_at _ _ _ _ _ ht hj)).eqTrans (involution _))
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans
    ((qmul_recode_right _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem pairing_eq (A B L d : PTm n) :
    Γ ⊢[PRAAx] pairing (rowGram A L d) (rowGram B L d) L L ≐ energy (crossGram A B L d) d d := by
  let J := adjoint A L d
  let K := adjoint B L d
  let C := rowGram A L d
  let D := rowGram B L d
  let E := crossGram A B L d
  have p := chain (post D L (row_star (Γ := Γ) A L d)) (flip (assoc C B K L L d L))
  have q := chain (pre K d (assoc (Γ := Γ) A J B L d L d)) (flip (assoc K A E d L d d))
  exact (trace_eq p).eqTrans ((cyclic _ K L d).eqTrans
    (trace_eq (chain q (post E d (flip (cross_star A B L d))))))

theorem moved_cross (T : PTm 3) (p U : PTm 2) (G L d g h y : PTm n)
    (e : Γ ⊢[PRAAx] step T p U G L d g y) (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] same (crossGram (translate T L d g y) (translate T L d h y) L d)
      (crossGram (translate T L d zero y) (translate T L d (inst2 p h (pairT g y)) y) L d) d d := by
  have t := e.andE₂.andE₂
  have z : Γ ⊢[PRAAx] carries T U L d g h (inst2 p h (pairT g y)) y := by
    ipra_elim t at h with [hh] using [permutes,subst_carries]
  unfold same
  ipra_enter [hi] with [e,z] using [subst_step,subst_carries,subst_crossGram,subst_translate]
  unfold row
  ipra_enter [hj] with [hi,e,z] using [subst_step,subst_carries,subst_crossGram,subst_translate]
  exact moved _ _ _ _ _ _ _ _ _ e.andE₁ e.andE₂.andE₁ z hi hj

theorem positive_type (T : PTm 3) (p inv U : PTm 2) (G L d y g h : PTm n)
    (a : Γ ⊢[PRAAx] action T p inv U G L d y)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] pairing (vector T L d g y) (vector T L d h y) L L ≐
      weight T L d (inst2 p h (pairT g y)) y := by
  have e : Γ ⊢[PRAAx] HeckeColengthFiniteInvolution.boundedLeftInverse p inv G (pairT g y) ⋏
      step T p U G L d g y := by
    ipra_elim a at g with [hg] using [action,subst_step,HeckeColengthFiniteInvolution.subst_boundedLeftInverse]
  exact (pairing_eq _ _ _ _).eqTrans (energy_eq (moved_cross T p U G L d g h y e.andE₂ hh))

#print axioms positive_type

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveType
