import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGrid

/-! Sum the lifted responses over all ordered tuples. The cost is
the square of the product of the radices times the local energy
product. No power of the dimension of the final tensor is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianGridSumSquaredNorm (row_energy_uniform_bound columnEnergyCaps)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalConvexSecants (scale)
open RationalNormalForm (normalize_well_formed)
open TerminalLiftTuple (count)
open TerminalLiftProduct (level lower)
open TerminalLiftResidual (norm)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def allTuples (I D x m : PTm n) := le one D ⋏ le one (count s.radix x m) ⋏
  Fm.all (lt (var 0) (count s.radix (Syn.shift x) (Syn.shift m)) ⟶
    s.stages (Syn.shift I) (Syn.shift D) (Syn.shift x) (var 0) (Syn.shift m))

def budget (I D x m : PTm n) :=
  scale (count s.radix x m*count s.radix x m) (level s.num s.den I D m x)

ipra_subst allTuples [Syn.subst_shift,Syn.shift_subst]
ipra_subst budget [scale,RationalArithmetic.subst_multiply,GaussianRationalSyntheticBounds.subst_natCode]

theorem denominator (I D x m : PTm n) (h : Γ ⊢[PRAAx] s.allTuples I D x m) :
    Γ ⊢[PRAAx] le one (lower s.den D m x) := by
  have hp := h.andE₂.andE₁
  have a := h.andE₂.andE₂
  ipra_specialize a at zero as z with [hp]
  exact (s.iterate I D x zero m h.andE₁ z).andE₁

theorem estimate (I D x m : PTm n) (h : Γ ⊢[PRAAx] s.allTuples I D x m) :
    Γ ⊢[PRAAx] rationalLE (norm (s.sum x m) (s.width x m) zero) (s.budget I D x m) := by
  refine rationalLE_congr (s.sum_energy x m) (.eqRefl _)
    (row_energy_uniform_bound s.finalCell (s.width x m) (count s.radix x m) (pairT x m)
      (level s.num s.den I D m x) (normalize_well_formed _ _ (s.denominator I D x m h)) ?_)
  unfold columnEnergyCaps
  ipra_enter [hp] with [h]
  ipra_scope p sh Δ shifting [I,D,x,m]
  have a := h.andE₂.andE₂
  ipra_specialize a at p as hz with [hp]
  exact rationalLE_congr (s.column_energy x' m' p).eqSymm (.eqRefl _)
    (s.iterate I' D' x' p m' h.andE₁ hz).andE₂

#print axioms denominator
#print axioms estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
