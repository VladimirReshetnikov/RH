import IPRADerivations.Algebra.FiniteFields.Words.FixedList
import IPRADerivations.Algebra.FiniteFields.Words.NormIndex
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving

/-! # Prime-field units are squares in even degree

For odd p and even d, the index of the scalar units is twice
(1 + p) / 2 times the geometric sum in p². Apply the existing
index formula for (p − 1)-st roots of unity inside the given field.
The square root and its inverse are both word terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit twice_half_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x : PTm n}

def halfScalarIndex (p d : PTm n) := halfUnit p * normIndex (p*p) (quo d two)

def scalarRootInv (p d H x : PTm n) :=
  power p d H (maximal p d H) (halfScalarIndex p d * rootIndex p d H (pred p) x)

def scalarRoot (p d H x : PTm n) := mul p d H x (scalarRootInv p d H x)

ipra_subst halfScalarIndex [subst_halfUnit,subst_normIndex,quo,two]
ipra_subst scalarRootInv [subst_power,subst_maximal,subst_halfScalarIndex,subst_rootIndex]
ipra_subst scalarRoot [subst_mul,subst_scalarRootInv]

theorem even_scalar_index (h : Γ ⊢[PRAAx] valid p d H)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (even : Γ ⊢[PRAAx] dvd two d) :
    Γ ⊢[PRAAx] size p d ≐ pred p * (two * halfScalarIndex p d) := by
  have pos2 := Common.one_le_mul _ _ (pos h) (pos h)
  have split : Γ ⊢[PRAAx] monus (p*p) one ≐ pred p * (two * halfUnit p) := by
    ipra_lc 𝔞(succ p) * natEq (Common.pos_of_one_le (pos h)) -
      𝔞(pred p) * natEq (twice_half_unit p odd) - natEq (eq_add_of_le pos2)
  have step : Γ ⊢[PRAAx] pw p d ≐ pw (p*p) (quo d two) :=
    (congrAp2 powF (factor_of_dvd even) (.eqRefl p)).eqTrans
      ((pw_pow p two (quo d two)).eqSymm.eqTrans (congrAp2 powF (.eqRefl _) (Common.pw_two p)))
  have eq := step.eqTrans ((normIndex_scale pos2 (quo d two)).eqTrans
    (congrAdd (.eqRefl one) (congrMul (.eqRefl _) split)))
  unfold halfScalarIndex
  ipra_lc natEq eq - natEq (cardinality h)

private theorem scalar_inverse_square (h : Γ ⊢[PRAAx] valid p d H)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (even : Γ ⊢[PRAAx] dvd two d)
    (hx : Γ ⊢[PRAAx] member p d x) (small : Γ ⊢[PRAAx] lt x p) :
    let t := scalarRootInv p d H x
    Γ ⊢[PRAAx] mul p d H x (mul p d H t t) ≐ one := by
  have e := root_index_exact h hx (root_of_fixed h hx (scalar_fixed h small))
  let k := halfScalarIndex p d * rootIndex p d H (pred p) x
  have twice : Γ ⊢[PRAAx] logarithm p d H x ≐ k + k := by
    apply Common.mul_cancel_eq (Common.pos_of_one_le (pred_pos h))
    have fac := (full_order h).eqTrans (even_scalar_index h odd even)
    unfold k
    ipra_lc natEq e + 𝔞(rootIndex p d H (pred p) x) * natEq fac
  have m := log_product h hx
  ipra_rw [twice,power_add h (maximal_mem h).andE₁] at m using [subst_mul,subst_power]
  exact m

theorem scalar_square_pair (h : Γ ⊢[PRAAx] valid p d H)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (even : Γ ⊢[PRAAx] dvd two d)
    (small : Γ ⊢[PRAAx] lt x p) (nz : Γ ⊢[PRAAx] neg (x ≐ zero)) :
    let b := scalarRoot p d H x
    let t := scalarRootInv p d H x
    Γ ⊢[PRAAx] member p d b ⋏ member p d t ⋏ mul p d H b b ≐ x ⋏ mul p d H b t ≐ one := by
  have hx : Γ ⊢[PRAAx] member p d x :=
    .andI (lt_of_lt_of_le small (le_base_pw h.andE₂.andE₁)) nz
  have ht : Γ ⊢[PRAAx] member p d (scalarRootInv p d H x) :=
    power_mem h (maximal_mem h) _
  have hb := closed h hx ht
  have inv := (assoc h hx.andE₁ ht.andE₁ ht.andE₁).eqTrans
    (scalar_inverse_square h odd even hx small)
  refine .andI hb (.andI ht (.andI ?_ inv))
  refine (assoc h hx.andE₁ ht.andE₁ hb.andE₁).eqTrans ?_
  have swap := (comm h _ _).eqTrans inv
  ipra_rw [swap] using [subst_mul]
  exact right_one h hx.andE₁

#print axioms even_scalar_index
#print axioms scalar_square_pair

end LeanProofs.IPRA.Algebra.FiniteFields
