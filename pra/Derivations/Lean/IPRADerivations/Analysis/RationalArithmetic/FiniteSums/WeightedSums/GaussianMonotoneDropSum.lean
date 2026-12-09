import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-!
# Telescoping finite Gaussian sum bounds from monotone natural drops

When each term of a finite Gaussian rational sum is bounded by `P · (g(i) - g(i+1)) + C`
at a common denominator `D ≥ 1` for a nonincreasing natural profile `g`, the total sum is
bounded by `P · (g(0) - g(N)) + N · C` at denominator `D`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMonotoneDropSum

open_ipra
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- A checked natural profile controls the actual row errors at one denominator. -/
def monotoneDropRows (f g : PTm 2) (L x y P C D : PTm k) : Fm PTm k := .all
  (lt (var 0) (Syn.shift L) ⟶
    le (inst2 g (succ (var 0)) (Syn.shift y)) (inst2 g (var 0) (Syn.shift y)) ⋏
    (le (inst2 g (var 0) (Syn.shift y)) (inst2 g zero (Syn.shift y)) ⋏
      bounded (inst2 f (var 0) (Syn.shift x))
        (Syn.shift P*monus (inst2 g (var 0) (Syn.shift y)) (inst2 g (succ (var 0)) (Syn.shift y))+Syn.shift C)
        (Syn.shift D)))

private def accumulator (f g : PTm 2) (N x y P C D j : PTm k) : Fm PTm k :=
  le j N ⟶ bounded (sum f j x) (P*monus (inst2 g zero y) (inst2 g j y)+j*C) D

ipra_subst monotoneDropRows [subst_inst2, Syn.subst_shift, Syn.shift_subst]
ipra_subst accumulator [subst_inst2, GaussianRationalFiniteSum.subst_sum]

theorem monotone_drop_row_at (f g : PTm 2) (L x y P C D i : PTm k) (h : Γ ⊢[PRAAx] monotoneDropRows f g L x y P C D)
    (hi : Γ ⊢[PRAAx] lt i L) : Γ ⊢[PRAAx]
    le (inst2 g (succ i) y) (inst2 g i y) ⋏ (le (inst2 g i y) (inst2 g zero y) ⋏
      bounded (inst2 f i x) (P*monus (inst2 g i y) (inst2 g (succ i) y)+C) D) := by
  have rule : Γ ⊢[PRAAx] lt i L ⟶
      le (inst2 g (succ i) y) (inst2 g i y) ⋏ (le (inst2 g i y) (inst2 g zero y) ⋏
        bounded (inst2 f i x) (P*monus (inst2 g i y) (inst2 g (succ i) y)+C) D) := by
    simpa only [monotoneDropRows, Fm.subst_imp, Fm.subst_and, subst_lt, subst_le, subst_inst2, GaussianRationalMetric.subst_bounded,
      PTm.subst_monus, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact .impE rule hi

private theorem drop_add (a b c : PTm k) (hab : Γ ⊢[PRAAx] le b a) (hbc : Γ ⊢[PRAAx] le c b) :
    Γ ⊢[PRAAx] monus a b + monus b c ≐ monus a c := by
  have e := natEq (eq_add_of_le hab)
  have f := natEq (eq_add_of_le hbc)
  have g := natEq (eq_add_of_le (le_trans hbc hab))
  apply deriveNat
  ipra_simps
  linear_combination -e-f+g

/-- Sum the row bounds by telescoping the natural profile. -/
theorem sum_bound_of_monotone_drops (f g : PTm 2) (N x y P C D : PTm k) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] monotoneDropRows f g N x y P C D) : Γ ⊢[PRAAx]
    bounded (sum f N x) (P*monus (inst2 g zero y) (inst2 g N y)+N*C) D := by
  let Δ := Γ.map Fm.shift
  let sh (v : PTm k) := Syn.shift v
  have rs : Δ ⊢[PRAAx] monotoneDropRows f g (sh N) (sh x) (sh y) (sh P) (sh C) (sh D) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_monotoneDropRows] using h.shift
  have d : Δ ⊢[PRAAx] le one (sh D) := Order.shift_one_le hD
  have all : Γ ⊢[PRAAx] .all (accumulator f g (sh N) (sh x) (sh y) (sh P) (sh C) (sh D) (var 0)) := by
    ipra_qfind (by simp [accumulator, bounded, RationalArgmin.rationalLE, Fm.QF, le_QF]) [sh, subst_accumulator]
    · unfold accumulator
      refine .impI (bound_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm ?_ (.eqRefl _)
        (GaussianMonicResidualRadius.zero_bounded zero D hD.wk))
      exact ((congrAdd (congrMul (.eqRefl _) (monus_self _)) (.eqRefl _)).eqTrans (by ipra_ring)).eqSymm
    · unfold accumulator at *
      ipra_enter [hi]
      let i : PTm (k+1) := var 0
      let Δi := lt i (sh N) :: accumulator f g (sh N) (sh x) (sh y) (sh P) (sh C) (sh D) i :: Δ
      have stepRow := monotone_drop_row_at f g _ _ _ _ _ _ i rs.wk.wk hi
      have inductionHypothesis : Δi ⊢[PRAAx] accumulator f g (sh N) (sh x) (sh y) (sh P) (sh C) (sh D) i := Prf.hyp1
      have prev := Prf.impE inductionHypothesis (le_trans (le_succ_self i) hi)
      have hsum := GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ d.wk.wk prev stepRow.andE₂.andE₂
      let initialDrop := monus (inst2 g zero (sh y)) (inst2 g i (sh y))
      let stepDrop := monus (inst2 g i (sh y)) (inst2 g (succ i) (sh y))
      have grouped : Δi ⊢[PRAAx]
          (sh P*initialDrop+i*sh C)+(sh P*stepDrop+sh C) ≐ sh P*(initialDrop+stepDrop)+succ i*sh C := by ipra_ring
      have hdrops := drop_add _ _ _ stepRow.andE₂.andE₁ stepRow.andE₁
      exact bound_congr (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
        (grouped.eqTrans (congrAdd (congrMul (.eqRefl _) hdrops) (.eqRefl _))) (.eqRefl _) hsum
  have inst : Γ ⊢[PRAAx] accumulator f g N x y P C D N := by
    simpa only [subst_accumulator, sh, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N
  exact .impE inst (le_refl _)

end LeanProofs.IPRA.Analysis.GaussianMonotoneDropSum
