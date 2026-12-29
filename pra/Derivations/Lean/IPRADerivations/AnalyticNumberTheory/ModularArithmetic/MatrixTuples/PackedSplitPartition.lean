import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitCount
import IPRADerivations.Foundations.BoundedSumSearch

/-! # A partition on the finite family, with a global multiplicity bound

Every unit in the covered family contributes exactly once. On an
arbitrary normalized rational input the count is zero or one, and
a nonzero count forces integrality in the original lattice. This
last assertion does not require the trace separation bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1210000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedReflection (sum_or_wit wit)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect wellFormedRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x K v i : PTm n}

theorem splitAt.count (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m K) ≐ one)
    (hv : Γ ⊢[PRAAx] lt v (L * pieceLimit p a m))
    (h : Γ ⊢[PRAAx] splitAt F G B p a m L x K v) :
    Γ ⊢[PRAAx] splitCount F G B p a m L x K ≐ one := by
  have ik := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  refine splitCount_of_hit hp tab ik hv ((splitIndicator_at F G B p a m L x K v).eqTrans ?_)
  exact (splitBit_match hp tab (splitRow_lt hv) ik unit _).iffMpr h

theorem splitCovered.count (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m K) ≐ one)
    (h : Γ ⊢[PRAAx] splitCovered F G B p a m L x K) :
    Γ ⊢[PRAAx] splitCount F G B p a m L x K ≐ one := by
  unfold splitCovered at h
  ipra_obtain ⟨hv,matchV⟩ := h with [hp,tab,unit] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_frameTest,subst_localPack,subst_splitAt,subst_splitCount,subst_pieceLimit]
  exact splitAt.count hp tab unit hv matchV

theorem splitTable.count (hp : Γ ⊢[PRAAx] prime p)
    (depth : Γ ⊢[PRAAx] le (splitDepth G m L x) a)
    (tab : Γ ⊢[PRAAx] splitTable F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m (inst2 G i x)) ≐ one) :
    Γ ⊢[PRAAx] splitCount F G B p a m L x (inst2 G i x) ≐ one :=
  splitCovered.count hp (splitTable.integrals tab) unit (splitTable.cover hp depth tab hi)

theorem splitCount_cases (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (wf : Γ ⊢[PRAAx] wellFormedRect K m m) :
    let c := splitCount F G B p a m L x K
    Γ ⊢[PRAAx] c ≐ zero ⋎ (integralRect p K m m ⋏ c ≐ one) := by
  let f := splitIndicator F G B
  let N := L * pieceLimit p a m
  let z := indicatorArgs p a m L x K
  have cases := splitIndicator_cases (Γ := Γ) F G B p a m L x K (wit f N z)
  ipra_cases (sum_or_wit f N z) as [miss,found] with [hp,tab,wf,cases]
  · exact .orI₁ miss
  have on := Prf.orE cases (.botE _ (found.andE₂.wk.impE Prf.hyp0)) Prf.hyp0
  have ik := splitPass.integral hp tab (splitRow_lt found.andE₁) wf (splitIndicator_pass on)
  exact .orI₂ (.andI ik (splitCount_of_hit hp tab ik found.andE₁ on))

theorem splitCount_bit (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (wf : Γ ⊢[PRAAx] wellFormedRect K m m) :
    Γ ⊢[PRAAx] Bit (splitCount F G B p a m L x K) :=
  .orE (splitCount_cases hp tab wf) (.orI₁ .hyp0) (.orI₂ Prf.hyp0.andE₂)

#print axioms splitAt.count
#print axioms splitCovered.count
#print axioms splitTable.count
#print axioms splitCount_cases
#print axioms splitCount_bit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
