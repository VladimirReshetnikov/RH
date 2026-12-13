import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialConvolution

/-! Product order for rational polynomials, including coefficients
past either input's degree bound. The statements use literal normalized
zero so they can be iterated on the coefficient-list program. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArithmetic (add add_guard multiply multiply_guard subst_multiply)
open RationalFiniteSum (canonical_equal)
open RationalGaussianEmbedding (scalarZero subst_scalarZero scalar_zero_represents)
open RationalNormalForm (wellFormed normalize_well_formed denominator_positive)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside)
open RationalPolynomialProductGaussianEmbedding
  (coefficient coefficient_zero coefficient_succ coefficient_well_formed subst_coefficient
   contribution contribution_inside contribution_outside product product_lookup subst_product)
open RationalRepresentations (represents_add represents_multiply represents_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem add_zero_right (x : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] add x scalarZero ≐ x := by
  have d := denominator_positive (Γ := Γ) x
  apply canonical_equal _ _ _ _ _ _ (add_guard _ _) hx
    (represents_add _ _ _ _ _ _ (represents_self x) (scalar_zero_represents one))
    (represents_self x) (Common.one_le_mul _ _ d (le_refl _)) d
  ipra_lc

theorem multiply_zero_left (x : PTm n) : Γ ⊢[PRAAx] multiply scalarZero x ≐ scalarZero := by
  apply canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
    (normalize_well_formed _ _ (le_refl one))
    (represents_multiply _ _ _ _ _ _ (scalar_zero_represents one) (represents_self x))
    (scalar_zero_represents one) (Common.one_le_mul _ _ (le_refl _) (denominator_positive _)) (le_refl _)
  ipra_lc

theorem multiply_zero_right (x : PTm n) : Γ ⊢[PRAAx] multiply x scalarZero ≐ scalarZero := by
  apply canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
    (normalize_well_formed _ _ (le_refl one))
    (represents_multiply _ _ _ _ _ _ (represents_self x) (scalar_zero_represents one))
    (scalar_zero_represents one) (Common.one_le_mul _ _ (denominator_positive _) (le_refl _)) (le_refl _)
  ipra_lc

def starts (A N u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (var 0) (Syn.shift u) ⟶ entry (Syn.shift A) (var 0) ≐ scalarZero)
ipra_subst starts [Syn.subst_shift,Syn.shift_subst]

theorem starts_at (A N u i : PTm n) (ha : Γ ⊢[PRAAx] starts A N u)
    (hi : Γ ⊢[PRAAx] lt i N) (hu : Γ ⊢[PRAAx] lt i u) :
    Γ ⊢[PRAAx] entry A i ≐ scalarZero := by
  ipra_elim ha at i with [hi,hu] using [starts,subst_entry,subst_scalarZero]

theorem padded_zero (A N u i : PTm n) (ha : Γ ⊢[PRAAx] starts A N u)
    (hu : Γ ⊢[PRAAx] lt i u) : Γ ⊢[PRAAx] padded A N i ≐ scalarZero := by
  ipra_cases (lt_or_le i N) as [inside,outside] with [ha,hu]
  · exact (padded_inside _ _ _ inside).eqTrans (starts_at _ _ _ _ ha inside hu)
  · exact padded_outside _ _ _ outside

private theorem contribution_zero (A B t M u v k i : PTm n)
    (ha : Γ ⊢[PRAAx] starts A t u) (hb : Γ ⊢[PRAAx] starts B (succ M) v)
    (hk : Γ ⊢[PRAAx] lt k (u+v)) (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] contribution A B M k i ≐ scalarZero := by
  ipra_cases (lt_or_le k i) as [late,early] with [ha,hb,hk,hi]
  · exact contribution_outside _ _ _ _ _ late
  refine (contribution_inside _ _ _ _ _ early).eqTrans ?_
  ipra_cases (lt_or_le i u) as [left,right] with [ha,hb,hk,hi,early]
  · ipra_rw [starts_at _ _ _ _ ha hi left] using [subst_multiply]
    exact multiply_zero_left _
  · have small : (le u i :: le i k :: Γ) ⊢[PRAAx] lt (monus k i) v := by
      ipra_le sl hk + sl right with natEq (eq_add_of_le early)
    ipra_rw [padded_zero _ _ _ _ hb small] using [subst_multiply]
    exact multiply_zero_right _

theorem coefficient_vanishes (A B t M u v k : PTm n)
    (ha : Γ ⊢[PRAAx] starts A t u) (hb : Γ ⊢[PRAAx] starts B (succ M) v)
    (hk : Γ ⊢[PRAAx] lt k (u+v)) :
    Γ ⊢[PRAAx] coefficient A B M t k ≐ scalarZero := by
  ipra_induct_upto t using [subst_coefficient,subst_scalarZero]
  · exact coefficient_zero _ _ _ _
  · ipra_step [ih,hi] with [ha,hb,hk] using [subst_starts,subst_coefficient,subst_scalarZero]
    have e := contribution_zero _ _ _ _ _ _ _ _ ha hb hk hi
    exact (coefficient_succ _ _ _ _ _).eqTrans ((RationalAlgebra.add_congr (.eqRefl _) e).eqTrans
      ((add_zero_right _ (coefficient_well_formed _ _ _ _ _)).eqTrans ih))

theorem product_starts (A B N M u v : PTm n)
    (ha : Γ ⊢[PRAAx] starts A (succ N) u) (hb : Γ ⊢[PRAAx] starts B (succ M) v) :
    Γ ⊢[PRAAx] starts (product A B N M) (succ (N+M)) (u+v) := by
  unfold starts
  ipra_enter [hi,hu] with [ha,hb] using [subst_starts,subst_product,subst_scalarZero]
  exact (product_lookup _ _ _ _ _ (Common.le_of_lt_succ hi)).eqTrans
    (coefficient_vanishes _ _ _ _ _ _ _ ha hb hu)

#print axioms coefficient_vanishes
#print axioms product_starts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
