import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumZetaCoordinate

/-! The Ramanujan coordinate commutes with specialization of a pair of
coefficient columns to c₀ + ω c₁. The sample ω is independent of the
cyclotomic phase indexing the trace. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumZetaCoordinateLinear

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TerminalVacuumZetaCoordinate (coordinate numerator exactBody arithmetic subst_arithmetic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (w x y : PTm n) := pairT w (pairT x y)
def combine (f g : PTm 2) : PTm 2 :=
  qadd (inst2 f (var 0) (fstT (sndT (var 1))))
    (qmul (fstT (var 1)) (inst2 g (var 0) (sndT (sndT (var 1)))))

ipra_subst data

theorem combine_at (f g : PTm 2) (w x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (combine f g) i (data w x y) ≐
      qadd (inst2 f i x) (qmul w (inst2 g i y)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,data w x y] (combine f g) ≐ _
  simp only [combine,subst_inst2,subst_qadd,subst_qmul,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have tail := snd_pair (Γ := Γ) w (pairT x y)
  exact qadd_congr (congrInst2 f (.eqRefl _) ((congrFst tail).eqTrans (fst_pair x y)))
    (qmul_congr (fst_pair w (pairT x y)) (congrInst2 g (.eqRefl _) ((congrSnd tail).eqTrans (snd_pair x y))))

private theorem weighted (a b w u : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd a (qmul w b)) u ≐ qadd (qmul a u) (qmul w (qmul b u)) :=
  (qmul_commutative _ _).eqTrans ((qmul_add _ _ _).eqTrans
    (qadd_congr (qmul_commutative _ _)
      ((qmul_commutative _ _).eqTrans (qmul_associative _ _ _))))

private theorem numerator_at (f : PTm 2) (P k x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (exactBody f) i (TerminalVacuumZetaCoordinate.data P k x) ≐
      qmul (inst2 f i x) (arithmetic P k i) := by
  ipra_eval [exactBody,TerminalVacuumZetaCoordinate.data,subst_arithmetic]
  exact qmul_congr (congrInst2 f (.eqRefl _) (snd_pair (pairT P k) x)) (.eqRefl _)

theorem numerator_linear (f g : PTm 2) (P k N w x y : PTm n) :
    Γ ⊢[PRAAx] numerator (combine f g) P k N (data w x y) ≐
      qadd (numerator f P k N x) (qmul w (numerator g P k N y)) := by
  ipra_qsum_congr [_hi] using [numerator,subst_data,TerminalVacuumZetaCoordinate.subst_data]
  ipra_scope i sh Δ
  let P' := sh P
  let k' := sh k
  let w' := sh w
  let x' := sh x
  let y' := sh y
  exact (numerator_at (combine f g) P' k' (data w' x' y') i).eqTrans
    ((qmul_congr (combine_at f g w' x' y' i) (.eqRefl _)).eqTrans
      ((weighted (inst2 f i x') (inst2 g i y') w' (arithmetic P' k' i)).eqTrans
        (qadd_congr (numerator_at f P' k' x' i).eqSymm (qmul_congr (.eqRefl _) (numerator_at g P' k' y' i).eqSymm))))

/-- Evaluation of the relative coefficient pair commutes with its
original trace coordinate, including the original normalization. -/
theorem coordinate_linear (f g : PTm 2) (P k N w x y : PTm n) :
    Γ ⊢[PRAAx] coordinate (combine f g) P k N (data w x y) ≐
      qadd (coordinate f P k N x) (qmul w (coordinate g P k N y)) := by
  unfold coordinate
  refine (qmul_congr (.eqRefl _) (numerator_linear f g P k N w x y)).eqTrans ?_
  refine (qmul_add _ _ _).eqTrans (qadd_congr (.eqRefl _) ?_)
  exact (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

#print axioms coordinate_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumZetaCoordinateLinear
