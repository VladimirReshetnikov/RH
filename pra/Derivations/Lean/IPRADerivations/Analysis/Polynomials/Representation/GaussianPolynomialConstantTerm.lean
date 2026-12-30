import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction

/-! # Appending a prescribed constant term

The higher coefficients freely specify a polynomial S. Attaching c
constructs the polynomial z S(z) + c with one additional slot,
including when S is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers

open_ipra

open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qzero qadd qmul canonical)
open GaussianRationalMonicReduction (constant constant_length constant_evaluation)
open GaussianRationalSyntheticCoefficientValues (qadd_recode_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_zero_right qzero_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm n}

def attach (S c : PTm n) :=
  added (appendZero S) (constant c (succ (length S))) (succ (length S))

ipra_subst attach

theorem attach_length (S c : PTm n) :
    Γ ⊢[PRAAx] length (attach S c) ≐ succ (length S) :=
  added_length _ _ _

theorem attach_evaluation (S c z : PTm n) :
    Γ ⊢[PRAAx] evaluate (attach S c) z ≐ qadd (qmul (evaluate S z) z) c :=
  (added_evaluation _ _ _ z (append_length S)
    (constant_length c _ (Common.one_le_succ _))).eqTrans
    ((qadd_congr (append_evaluation S z) (constant_evaluation c _ z)).eqTrans
      (qadd_recode_right _ _))

theorem attach_center (S : PTm n) (hc : Γ ⊢[PRAAx] canonical c) :
    Γ ⊢[PRAAx] evaluate (attach S c) qzero ≐ c :=
  (attach_evaluation S c qzero).eqTrans
    ((qadd_congr (qmul_zero_right _) (.eqRefl c)).eqTrans (qzero_add c hc))

#print axioms attach_length
#print axioms attach_evaluation
#print axioms attach_center

end LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers
