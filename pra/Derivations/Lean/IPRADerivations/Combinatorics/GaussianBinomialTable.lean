import IPRADerivations.Combinatorics.GaussianBinomialScaling
import IPRADerivations.Combinatorics.GaussianBinomialTransfer

/-! # An integral table for the change in Gaussian coefficients

Given a dimension a and a width h ≤ a, the triangular table takes
the weighted counts for a to the weighted counts for a−h. The weight
parameter increases by h and the only remaining factor is the common
scale p^μ. Stating the result for any bounded sum with the specified
entries allows callers to choose the layout of the table. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Combinatorics.GaussianBinomial

open_ipra exports
open LeanProofs.IPRA.Foundations
open FrameMoments (sign subst_sign)
open GaussianBinomialScaling
  (entryExponent subst_entryExponent rowExponent padding subst_padding common_power entry_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q z μ b T N a h i j : PTm n}

def weightedCount (q z N a j : PTm n) := pw z (N*j) * qBinom q a j

def integralEntry (p q μ b T N h i j : PTm n) :=
  sign (monus i j) * ZT.ofNat (multichoose q h (monus i j) * pw p (entryExponent μ b T N i j))

ipra_subst weightedCount [subst_qBinom]
ipra_subst integralEntry [ZT.subst_mul,ZT.subst_ofNat,subst_sign,subst_multichoose,subst_entryExponent]

private theorem split_power (z N : PTm n) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] pw z (N*i) ≐ pw z (N*j) * pw z (N*monus i j) :=
  (congrAp2 powF ((congrMul (.eqRefl _) (eq_add_of_le hj)).eqTrans (mul_add _ _ _))
    (.eqRefl _)).eqTrans (pw_add _ _ _)

theorem integralEntry_mul (μ T N a h : PTm n) (hz : Γ ⊢[PRAAx] z ≐ pw p b)
    (hq : Γ ⊢[PRAAx] q ≐ z*z) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] ZT.eq
      (integralEntry p q μ b T N h i j * ZT.ofNat (weightedCount q z N a j))
      (ZT.ofNat (pw p (padding μ b T i) * pw z (N*i)) * transferTerm q a h i j) := by
  apply ZT.derive
  simp only [integralEntry,weightedCount,transferTerm,ZT.toZ_mul,ZT.toZ_ofNat,
    ← natEq (entry_power μ T N i j hz hq),natEq (split_power z N hj),Q.mk_mul,map_mul]
  ring

theorem weighted_transfer (N a : PTm n) (hz : Γ ⊢[PRAAx] z ≐ pw p b)
    (hq : Γ ⊢[PRAAx] q ≐ z*z) (hp : Γ ⊢[PRAAx] le two q)
    (hh : Γ ⊢[PRAAx] h ≐ succ T) (ha : Γ ⊢[PRAAx] le h a)
    (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (pw p (padding μ b T i) * pw z (N*i)) * transferSum q a h i)
      (ZT.ofNat (pw p μ * weightedCount q z (N+h) (monus a h) i)) := by
  have square := (congrAp2 powF (.eqRefl (h*i)) hq).eqTrans (pw_mul_bases _ _ _)
  have add := (congrAp2 (Γ := Γ) powF (add_mul N h i) (.eqRefl z)).eqTrans (pw_add _ _ _)
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_eq (transfer_sum hp ha i)]
  simp only [weightedCount,ZT.toZ_ofNat,natEq square,natEq add,
    ← natEq (common_power hz hq hh cover),Q.mk_mul,map_mul]
  ring

def appliesRow (f : ZB) (x p q z μ b T N a h i : PTm n) :=
  let s := fun v : PTm n => Syn.shift v
  Fm.all (lt (var 0) (succ (s i)) ⟶ ZT.eq (f.val (var 0) (s x))
    (integralEntry (s p) (s q) (s μ) (s b) (s T) (s N) (s h) (s i) (var 0) *
      ZT.ofNat (weightedCount (s q) (s z) (s N) (s a) (var 0))))

ipra_subst appliesRow [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZB.subst_val,
  ZT.subst_mul,subst_integralEntry,ZT.subst_ofNat,subst_weightedCount]

theorem integral_table {f : ZB} {x : PTm n} (hz : Γ ⊢[PRAAx] z ≐ pw p b)
    (hq : Γ ⊢[PRAAx] q ≐ z*z) (hp : Γ ⊢[PRAAx] le two q)
    (hh : Γ ⊢[PRAAx] h ≐ succ T) (ha : Γ ⊢[PRAAx] le h a)
    (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ)
    (test : Γ ⊢[PRAAx] appliesRow f x p q z μ b T N a h i) :
    Γ ⊢[PRAAx] ZT.eq (f.sum (succ i) x)
      (ZT.ofNat (pw p μ * weightedCount q z (N+h) (monus a h) i)) := by
  apply ZT.derive
  refine Eq.trans ?_ (ZT.toZ_eq (weighted_transfer N a hz hq hp hh ha cover))
  rw [ZT.toZ_mul]
  unfold transferSum
  refine ZB.toZ_sum_scale _ _ _ _ _ _ ?_
  unfold appliesRow at test
  ipra_enter [hj] with [hz,hq] using [ZT.subst_ofNat,subst_padding,subst_transferArgs]
  apply ZT.derive
  conv_rhs => rw [ZT.toZ_mul,ZT.toZ_eq (transferBody_at _ _ _ _ _)]
  erw [ZT.toZ_eq (test.allOpen.wk.impE hj),ZT.toZ_eq (integralEntry_mul _ _ _ _ _ hz hq
    (Order.le_of_lt_succ hj)),ZT.toZ_mul]
  rfl

#print axioms integralEntry_mul
#print axioms weighted_transfer
#print axioms integral_table

end LeanProofs.IPRA.Combinatorics.GaussianBinomial
