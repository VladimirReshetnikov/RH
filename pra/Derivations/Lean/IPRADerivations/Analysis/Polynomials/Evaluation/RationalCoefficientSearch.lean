import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.Polynomials.Representation.GaussianEmbedding.RationalPolynomialDegreeGaussianEmbedding

/-! Scan exactly the first `m` rational coefficients, allowing an empty list.
The first nonzero coefficient is detected by its represented value. The
returned index is `m` when all the coefficients vanish. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoefficientSearch

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qzero)
open RationalGaussianEmbedding (embed scalarZero scalar_recode_equal scalar_recode_zero zero_iff)
open RationalPolynomialDegreeGaussianEmbedding (zeroBit zero_bit_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P m i : PTm n}

def index (P m : PTm n) := Search.mu zeroBit m P

ipra_subst index [Search.mu]

theorem index_le (P m : PTm n) : Γ ⊢[PRAAx] le (index P m) m :=
  (Search.search_spec (f := zeroBit) m zero P).andE₁

theorem zero_before (h : Γ ⊢[PRAAx] lt i (index P m)) :
    Γ ⊢[PRAAx] embed (entry P i) ≐ qzero := by
  have miss := Search.search_minimal (f := zeroBit) h
  rw [zero_bit_at] at miss
  ipra_cases (eq_or_ne (RationalArithmetic.recode (entry P i)) scalarZero) as [e,ne] with [miss]
  · exact (zero_iff _).iffMpr (RationalGaussianEmbedding.rational_equal_of_scalar_recode _ _
      (e.eqTrans scalar_recode_zero.eqSymm))
  · exact .botE _ (miss.impE (eqb_of_ne ne))

theorem nonzero_at_index (h : Γ ⊢[PRAAx] lt (index P m) m) :
    Γ ⊢[PRAAx] neg (embed (entry P (index P m)) ≐ qzero) := by
  have hit := (Search.search_spec (f := zeroBit) m zero P).andE₂.andE₁.impE h
  rw [zero_bit_at] at hit
  refine .impI (succ_ne_zero ((eqb_of_eq ?_).eqSymm.eqTrans hit.wk))
  exact (scalar_recode_equal _ _ ((zero_iff _).iffMp Prf.hyp0)).eqTrans scalar_recode_zero

#print axioms zero_before
#print axioms nonzero_at_index

end LeanProofs.IPRA.Analysis.RationalCoefficientSearch
