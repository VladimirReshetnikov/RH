import IPRADerivations.Algebra.DividedPowers.TablePicard
import IPRADerivations.Algebra.DividedPowers.TableLogDerivative
import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic

/-! # First-order linear equations on divided-power tables have solutions

For tables `a`, `b` and a coefficient vector `x₀` there is a table `Z` with
`Z′ = a·Z + b` and constant term `1·x₀`, the reduction of `x₀`
(`table_inhomogeneous_exists`).

Variation of constants: with `E′ = a·E`, `E(0) = 1` from
`table_log_derivative_exists`, and `G` an inverse of `E`
(`table_unit_of_constant_inverse`), take `Z = E·W` where `W` has constant
term `x₀` and slope `b·G` (`slope_table_cons`). No entry is divided by an
integer, and neither the length nor the modulus needs a numeral bound.
`exists_log_derivative` and `exists_inhomogeneous` are the forms with classes
of tables as coefficients, the shape in which theorems on theta quotients
state their hypotheses (for example `Z′ = −W·Z`).

Two solutions with the same reduced constant term agree one row beyond the
length of the context (`table_inhomogeneous_unique`, from `table_linear_zero`
applied to their difference). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
/-- An entry of the derivative of `tableCons`. -/
theorem table_diff_cons_at (N x A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (tableDiff N (tableCons (succ N) x A)) i ≐ entry A i :=
  (table_diff_at _ _ _ hi).eqTrans (table_cons_succ _ _ _ _ (Common.succ_le_succ hi))

/-- The slope of the table with constant term `x` and tail `A` is the class of `A`. -/
theorem slope_table_cons (c : TableContext Γ) (x A : PTm n) :
    slope c (tableCons (succ c.N) x A) = ofTable c A := by
  unfold slope
  refine of_table_prefix c _ _ ?_
  ipra_enter [hi] using [subst_tableDiff,subst_tableCons,subst_entry]
  exact table_diff_cons_at _ _ _ _ hi

variable [ModularCoefficients] (c : TableContext Γ)

/-- For tables `a`, `b` and a vector `x₀` there is a table `Z` with `Z′ = a·Z + b` and constant
term `1·x₀`. -/
theorem table_inhomogeneous_exists (a b x₀ : PTm n) :
    ∃ Z : PTm n,
      (Γ ⊢[PRAAx] entry Z zero ≐ coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) x₀) ∧
      slope c Z = ofTable c a * ofTable c Z + ofTable c b := by
  obtain ⟨E, hE, sE⟩ := table_log_derivative_exists c a
  have uE : IsUnit (ofTable c E) :=
    table_unit_of_constant_inverse c E (coeffUnit c.q c.F c.R c.S)
      ((mul_pair_congr _ _ _ _ (.eqRefl _) hE).eqTrans (unit_square _ _ _ _ c.hq c.hF c.hR))
  obtain ⟨g, hg⟩ := uE.exists_left_inv
  induction g using table_ind c with
  | _ G =>
    have sW : slope c (tableCons (succ c.N) x₀ (tableMul c.q c.F c.R c.S c.N b G)) =
        ofTable c b * ofTable c G := (slope_table_cons c x₀ _).trans (of_table_mul c b G)
    refine ⟨tableMul c.q c.F c.R c.S (succ c.N) E
      (tableCons (succ c.N) x₀ (tableMul c.q c.F c.R c.S c.N b G)), ?_, ?_⟩
    · exact (table_mul_at_zero _ _ _ _ _ _ _ (table_modulus_pos c) (Common.one_le_succ _)).eqTrans
        (mul_pair_congr _ _ _ _ hE (table_cons_zero _ _ _ (Common.one_le_succ _)))
    · have key : ofTable c E * (ofTable c b * ofTable c G) = ofTable c b := by
        rw [show ofTable c E * (ofTable c b * ofTable c G) =
          ofTable c b * (ofTable c G * ofTable c E) by ring, hg, _root_.mul_one]
      rw [slope_mul c _ _ _ (le_refl _), sE, sW, of_table_mul_long c _ _ _ (le_succ_self _), key]
      ring

/-- Two solutions of `Z′ = a·Z + b` with the same reduced constant term agree one row beyond the
length of the context. -/
theorem table_inhomogeneous_unique {Z₁ Z₂ a b x : PTm n}
    (h₁ : Γ ⊢[PRAAx] entry Z₁ zero ≐ x) (h₂ : Γ ⊢[PRAAx] entry Z₂ zero ≐ x)
    (hx : Γ ⊢[PRAAx] coeffScale c.q c.F one x ≐ x)
    (e₁ : slope c Z₁ = ofTable c a * ofTable c Z₁ + ofTable c b)
    (e₂ : slope c Z₂ = ofTable c a * ofTable c Z₂ + ofTable c b) :
    ofTable (atLength c (succ c.N)) Z₁ = ofTable (atLength c (succ c.N)) Z₂ := by
  have pos := Common.one_le_succ (Γ := Γ) c.N
  have init : Γ ⊢[PRAAx] entry (jetAdd c.q c.F (succ c.N) Z₁
      (jetScale c.q c.F (succ c.N) (pred c.q) Z₂)) zero ≐ coeffZero c.q c.F :=
    (jet_add_at _ _ _ _ _ _ pos).eqTrans
      ((sum_congr _ _ h₁ ((jet_scale_at _ _ _ _ _ _ pos).eqTrans
        (scalar_right_congr _ _ _ h₂))).eqTrans
        (coeff_add_inverse c.q c.F x (table_modulus_pos c) hx))
  have val : ofTable c (jetAdd c.q c.F (succ c.N) Z₁
      (jetScale c.q c.F (succ c.N) (pred c.q) Z₂)) = ofTable c Z₁ - ofTable c Z₂ := by
    rw [of_table_add_long c _ _ _ (le_succ_self _), of_table_neg_long c _ _ (le_succ_self _),
      sub_eq_add_neg]
  have eqn : ofTable c (jetUnit c.q c.F c.R c.S (succ c.N)) *
      slope c (jetAdd c.q c.F (succ c.N) Z₁ (jetScale c.q c.F (succ c.N) (pred c.q) Z₂)) =
      ofTable c a * ofTable c (jetAdd c.q c.F (succ c.N) Z₁
        (jetScale c.q c.F (succ c.N) (pred c.q) Z₂)) := by
    rw [of_table_unit_long c _ (le_succ_self _), slope_add c _ _ _ (le_refl _),
      slope_neg c _ _ (le_refl _), val, e₁, e₂]
    ring
  have z : ofTable (atLength c (succ c.N)) (jetAdd c.q c.F (succ c.N) Z₁
      (jetScale c.q c.F (succ c.N) (pred c.q) Z₂)) = 0 :=
    table_linear_zero c _ _ (ofTable c a) (jet_unit_at_zero _ _ _ _ _ pos) init eqn
  rw [of_table_add_long _ _ _ _ (le_refl _), of_table_neg_long _ _ _ (le_refl _)] at z
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using z)

omit [ModularCoefficients] in
/-- For every class `a` of tables there is a table `Z` with constant term one and `Z′ = a·Z`. -/
theorem exists_log_derivative (a : Carrier c) :
    ∃ Z : PTm n, (Γ ⊢[PRAAx] entry Z zero ≐ coeffUnit c.q c.F c.R c.S) ∧
      slope c Z = a * ofTable c Z := by
  induction a using table_ind c with
  | _ A => exact table_log_derivative_exists c A

/-- For classes `a`, `b` and a vector `x₀` there is a table `Z` with `Z′ = a·Z + b` and constant
term `1·x₀`. -/
theorem exists_inhomogeneous (a b : Carrier c) (x₀ : PTm n) :
    ∃ Z : PTm n,
      (Γ ⊢[PRAAx] entry Z zero ≐ coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) x₀) ∧
      slope c Z = a * ofTable c Z + b := by
  induction a using table_ind c with
  | _ A =>
    induction b using table_ind c with
    | _ B => exact table_inhomogeneous_exists c A B x₀

#print axioms table_diff_cons_at
#print axioms exists_log_derivative
#print axioms exists_inhomogeneous
#print axioms table_inhomogeneous_unique
#print axioms slope_table_cons
#print axioms table_inhomogeneous_exists

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
