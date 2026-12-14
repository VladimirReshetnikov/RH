import IPRADerivations.Algebra.FiniteSeries.JetEvaluation
import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.WordHomogeneous

/-! # Evaluation and homogeneity under a coefficient map

Evaluation reads d+1 univariate coefficients and computes a series of
length N. Mapping each table at its own length preserves the result. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_eval (f : PTm 2) (Q F R S q J r t x d N Z A : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q F R S q J r t x) :
    Γ ⊢[PRAAx] jetMap f N x (evalJet Q F R S d N Z A) ≐
      evalJet q J r t d N (jetMap f N x Z) (jetMap f (succ d) x A) := by
  refine jet_map_sum f (taylorBody jetEntry) (taylorBody jetEntry)
    Q F R S q J r t x N (succ d) _ _ hom ?_
  ipra_enter [hi] with [hom] using [subst_coeffHom,subst_jetMap,subst_taylorData]
  refine (jet_map_congr f _ _ (taylor_body_at jetEntry _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (jet_map_act f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine Prf.eqTrans ?_ (taylor_body_at jetEntry _ _ _ _ _ _ _ _).eqSymm
  refine jet_act_congr _ _ _ _ _ ?_ (jet_map_power f _ _ _ _ _ _ _ _ _ _ _ _ hom)
  exact (congrInst2 f (jet_entry _ _) (.eqRefl _)).eqTrans
    ((jet_entry _ _).eqTrans (jet_map_at f _ _ _ _ hi)).eqSymm

theorem jet_map_homogeneous (f : PTm 2) (Q F R S q J r t x d L a Z : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q F R S q J r t x)
    (degree : Γ ⊢[PRAAx] wordHomogeneous Q F d L a Z) :
    Γ ⊢[PRAAx] wordHomogeneous q J d L a (jetMap f (wordLength d L) x Z) := by
  unfold wordHomogeneous
  ipra_enter [hi,off] with [hom,degree] using
    [subst_coeffHom,subst_wordHomogeneous,subst_jetMap,subst_wordLength]
  refine (jet_map_at f _ _ _ _ hi).eqTrans ?_
  exact (congrInst2 f (word_homogeneous_at _ _ _ _ _ _ _ degree hi off) (.eqRefl _)).eqTrans hom.andE₁

#print axioms jet_map_eval
#print axioms jet_map_homogeneous

end LeanProofs.IPRA.Algebra.FiniteSeries
