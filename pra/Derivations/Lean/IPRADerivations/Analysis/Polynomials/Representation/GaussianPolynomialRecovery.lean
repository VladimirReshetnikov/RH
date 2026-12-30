import IPRADerivations.Core.Descent
import IPRADerivations.Analysis.Polynomials.Representation.GaussianPolynomialConstantTerm
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialPrefixZero

/-! # Recovering a polynomial from its positive powers and center

Read the first m slots of a Horner list of length m+1 and attach
its value at zero. Evaluation is unchanged even if the original
constant coefficient needed recoding. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate horner hornerF horner_succ horner_congr_entries qzero)
open GaussianPolynomialLowPrefix (evaluate_zero)
open GaussianRationalSyntheticCoefficientValues (qadd_recode_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalLinearProduct (qadd_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m x c : PTm n}

def higher (f : PTm 1) : PTm 2 := entry (inst1 f (var 1)) (var 0)

theorem higher_evaluation (f : PTm 1) (m x z : PTm n) :
    Γ ⊢[PRAAx] evaluate (sequence (higher f) m x) z ≐ horner (inst1 f x) z m := by
  refine (congrAp3 hornerF (sequence_length (higher f) m x) (.eqRefl _) (.eqRefl _)).eqTrans
    (horner_congr_entries _ _ _ _ _ ?_ (le_refl m))
  ipra_enter [hi]
  refine (sequence_decode (higher f) hi).eqTrans ?_
  simp only [inst2,higher,Foundations.MasterCertificate.subst_entry,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

theorem recover (f : PTm 1) (z : PTm n)
    (len : Γ ⊢[PRAAx] length (inst1 f x) ≐ succ m)
    (center : Γ ⊢[PRAAx] evaluate (inst1 f x) qzero ≐ c) :
    Γ ⊢[PRAAx] evaluate (attach (sequence (higher f) m x) c) z ≐ evaluate (inst1 f x) z := by
  have eq := center.eqSymm.eqTrans (evaluate_zero _ _ len)
  refine (attach_evaluation _ _ z).eqTrans ((qadd_congr
    (qmul_congr (higher_evaluation f m x z) (.eqRefl z)) eq).eqTrans ?_)
  exact (qadd_recode_right _ _).eqTrans ((horner_succ _ _ _).eqSymm.eqTrans
    (congrAp3 hornerF len (.eqRefl _) (.eqRefl z)).eqSymm)

theorem recover_zero (f : PTm 1) (z : PTm n)
    (len : Γ ⊢[PRAAx] length (inst1 f x) ≐ succ m)
    (center : Γ ⊢[PRAAx] evaluate (inst1 f x) qzero ≐ qzero) :
    Γ ⊢[PRAAx] evaluate (appendZero (sequence (higher f) m x)) z ≐ evaluate (inst1 f x) z :=
  (append_evaluation _ _).eqTrans ((qadd_zero_right _ (GaussianRationalHorner.qmul_canonical _ _)).eqSymm.eqTrans
    ((attach_evaluation _ _ _).eqSymm.eqTrans (recover f z len center)))

#print axioms higher_evaluation
#print axioms recover
#print axioms recover_zero

end LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers
