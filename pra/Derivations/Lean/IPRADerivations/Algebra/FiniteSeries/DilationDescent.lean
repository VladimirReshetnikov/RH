import IPRADerivations.Algebra.FiniteSeries.JetMapScale
import IPRADerivations.Algebra.FiniteSeries.DegreeWeights
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization
import IPRADerivations.Foundations.SequenceEntries

/-! # Descend a dilation witness along a coefficient retraction

The reverse map only needs to respect scalar multiplication. It
retracts the forward map on normalized coefficients, which include
all coefficients of products. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def coeffRetraction (f g : PTm 2) (q F x y : PTm n) :=
  Fm.all (coeffScale (Syn.shift q) (Syn.shift F) one (var 0) ≐ var 0 ⟶
    inst2 g (inst2 f (var 0) (Syn.shift x)) (Syn.shift y) ≐ var 0)
omit [Coefficients] in
ipra_subst coeffRetraction [subst_inst2,subst_coeffScale,Syn.subst_shift,Syn.shift_subst]

def homNatScale (g : PTm 2) (Q J q F y : PTm n) :=
  Fm.all (homScale g (Syn.shift Q) (Syn.shift J) (Syn.shift q) (Syn.shift F)
    (Syn.shift y) (var 0) (var 0))
omit [Coefficients] in
ipra_subst homNatScale [subst_homScale,Syn.subst_shift,Syn.shift_subst]

theorem coeff_retraction_at (f g : PTm 2) (q F x y a : PTm n)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g q F x y)
    (fixed : Γ ⊢[PRAAx] coeffScale q F one a ≐ a) :
    Γ ⊢[PRAAx] inst2 g (inst2 f a x) y ≐ a := by
  ipra_elim ret at a with [fixed] using [coeffRetraction,subst_inst2,subst_coeffScale]

theorem hom_nat_scale_at (g : PTm 2) (Q J q F y a : PTm n)
    (scal : Γ ⊢[PRAAx] homNatScale g Q J q F y) :
    Γ ⊢[PRAAx] homScale g Q J q F y a a := by
  ipra_elim scal at a using [homNatScale,subst_homScale]

theorem jet_map_retraction (f g : PTm 2) (q F x y N A : PTm n)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g q F x y)
    (fixed : Γ ⊢[PRAAx] jetScale q F N one A ≐ A) :
    Γ ⊢[PRAAx] jetMap g N y (jetMap f N x A) ≐ A := by
  refine Prf.eqTrans ?_ fixed
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [ret,fixed] using [subst_coeffRetraction,subst_jetMap,subst_jetScale]
  have e := entry_congr fixed (.eqRefl (var 0))
  refine (jet_map_at g _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ e.eqSymm)
  refine (congrInst2 g (jet_map_at f _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact coeff_retraction_at _ _ _ _ _ _ _ ret ((jet_scale_at _ _ _ _ _ _ hi).eqSymm.eqTrans e)

theorem jet_map_degree_weights (g w : PTm 2) (Q J q F y d L B z : PTm n)
    (scal : Γ ⊢[PRAAx] homNatScale g Q J q F y) :
    Γ ⊢[PRAAx] jetMap g (wordLength d L) y (degreeWeights w Q J d L B z) ≐
      degreeWeights w q F d L (jetMap g (wordLength d L) y B) z := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [scal] using [subst_homNatScale,subst_jetMap,subst_degreeWeights,subst_wordLength]
  refine (jet_map_at g _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (degree_weight_at w _ _ _ _ _ _ _ hi).eqSymm)
  refine (congrInst2 g (degree_weight_at w _ _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_scale g _ _ _ _ _ _ _ _ (hom_nat_scale_at g _ _ _ _ _ _ scal)).eqTrans
    (scalar_right_congr _ _ _ (jet_map_at g _ _ _ _ hi).eqSymm)

theorem word_dilation_descent (f g : PTm 2) (q F J x y d L p A B : PTm n)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g q F x y)
    (scal : Γ ⊢[PRAAx] homNatScale g q J q F y)
    (fixed : Γ ⊢[PRAAx] jetScale q F (wordLength d L) one A ≐ A)
    (eq : Γ ⊢[PRAAx] jetMap f (wordLength d L) x A ≐ wordDilation q J d L p B) :
    Γ ⊢[PRAAx] A ≐ wordDilation q F d L p (jetMap g (wordLength d L) y B) := by
  refine (jet_map_retraction f g _ _ _ _ _ _ ret fixed).eqSymm.eqTrans ?_
  exact (jet_map_congr g _ _ eq).eqTrans (jet_map_degree_weights g _ _ _ _ _ _ _ _ _ _ scal)

theorem word_dilation_descent_product (f g : PTm 2) (q F J R S x y d L p U V B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g q F x y)
    (scal : Γ ⊢[PRAAx] homNatScale g q J q F y)
    (eq : Γ ⊢[PRAAx] jetMap f (wordLength d L) x (jetMul q F R S (wordLength d L) U V) ≐
      wordDilation q J d L p B) :
    Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) U V ≐
      wordDilation q F d L p (jetMap g (wordLength d L) y B) :=
  word_dilation_descent _ _ _ _ _ _ _ _ _ _ _ _ ret scal (jet_scale_one_product _ _ _ _ _ _ _ hq) eq

#print axioms subst_coeffRetraction
#print axioms subst_homNatScale
#print axioms coeff_retraction_at
#print axioms hom_nat_scale_at
#print axioms jet_map_retraction
#print axioms jet_map_degree_weights
#print axioms word_dilation_descent
#print axioms word_dilation_descent_product

end LeanProofs.IPRA.Algebra.FiniteSeries
