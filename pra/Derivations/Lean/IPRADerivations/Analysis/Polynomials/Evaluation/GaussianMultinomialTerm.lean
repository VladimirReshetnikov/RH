import IPRADerivations.Combinatorics.Multinomial.KernelBoundary
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerMonomial
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # Shifting a weighted Gaussian monomial by one letter

Only supported monomials need the no-carry condition. The shifted
term law therefore holds at every index, even on the zero tails. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Analysis.GaussianMultinomial

open_ipra
open LeanProofs.IPRA.Combinatorics.Multinomial
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word word_letter)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
  (monomial subst_monomial monomial_add monomial_at monomial_zero monomial_congr)
open RationalSignedInteger (natCode subst_natCode natCode_congr)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_zero embed_one)
open GaussianRationalHorner (qmul subst_qmul qzero)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qmul_zero_left)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X T N e t v c : PTm n}

def weighted (X T N e c : PTm n) :=
  qmul (embed (natCode c)) (monomial X (succ T) N e)

def term (X T N e t : PTm n) := weighted X T N e (kernelWeight T N e t)
def shifted (X T N e t v : PTm n) := weighted X T N e (shiftedWeight T N e t v)
ipra_subst [weighted,term,shifted]

theorem weighted_zero (X T N e : PTm n) (z : Γ ⊢[PRAAx] c ≐ zero) :
    Γ ⊢[PRAAx] weighted X T N e c ≐ qzero :=
  (qmul_congr ((embed_congr (natCode_congr z)).eqTrans embed_zero)
    (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem term_origin (X T N : PTm n) : Γ ⊢[PRAAx] term X T N zero zero ≐ qone :=
  (qmul_congr ((embed_congr (natCode_congr (kernel_origin T N))).eqTrans embed_one)
    (monomial_zero _ _ _)).eqTrans (qmul_one_right _ qone_canonical)

theorem term_initial (X T N : PTm n) (he : Γ ⊢[PRAAx] lt zero e) :
    Γ ⊢[PRAAx] term X T N e zero ≐ qzero :=
  weighted_zero _ _ _ _ ((kernel_initial _ _ _).eqTrans (eqb_of_ne (Common.ne_of_lt he)))

theorem shifted_prefix (X N t : PTm n) (he : Γ ⊢[PRAAx] lt e (pw (succ T) v)) :
    Γ ⊢[PRAAx] shifted X T N e t v ≐ qzero :=
  weighted_zero _ _ _ _ (shifted_before _ _ he)

theorem shifted_suffix (X : PTm n) (hv : Γ ⊢[PRAAx] lt v N) (room : Γ ⊢[PRAAx] le (succ t) T)
    (he : Γ ⊢[PRAAx] le (pw (succ T) N) e) :
    Γ ⊢[PRAAx] shifted X T N e t v ≐ qzero :=
  weighted_zero _ _ _ _ (shifted_tail hv room he)

theorem shifted_term (X e : PTm n) (hv : Γ ⊢[PRAAx] lt v N)
    (room : Γ ⊢[PRAAx] le (succ t) T) :
    Γ ⊢[PRAAx] shifted X T N (pw (succ T) v + e) t v ≐
      qmul (term X T N e t) (entry X v) := by
  refine (qmul_congr (embed_congr (natCode_congr (shifted_after _ _ _ _ _))) (.eqRefl _)).eqTrans ?_
  ipra_cases word_cases T N e t as [w,off] with [room,hv]
  · have pos := le_trans (Common.one_le_succ _) room
    have p := monomial_add X w (word_letter _ _ _ pos hv)
      (le_congr (succ_eq_add_one _) (.eqRefl _) room)
    refine Prf.eqTrans ?_ (qmul_associative _ _ _).eqSymm
    refine qmul_congr (.eqRefl _) ((monomial_congr (add_comm _ _)).eqTrans (p.eqTrans ?_))
    exact (qmul_congr (.eqRefl _) (monomial_at _ _ _ _ (Order.succ_le_succ pos) hv)).eqTrans
      (qmul_recode_right _ _)
  · exact (weighted_zero _ _ _ _ (kernel_off off)).eqTrans
      ((qmul_congr (weighted_zero _ _ _ _ (kernel_off off)) (.eqRefl _)).eqTrans
        (qmul_zero_left _)).eqSymm

#print axioms subst_weighted
#print axioms subst_term
#print axioms subst_shifted
#print axioms weighted_zero
#print axioms term_origin
#print axioms term_initial
#print axioms shifted_prefix
#print axioms shifted_suffix
#print axioms shifted_term

end LeanProofs.IPRA.Analysis.GaussianMultinomial
