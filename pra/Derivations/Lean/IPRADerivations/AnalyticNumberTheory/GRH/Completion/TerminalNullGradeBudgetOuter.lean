import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetHeight

/-! Account for arbitrary source multiplicities in the outer
multinomial coefficient, including the single partner direction. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
local notation "ctx" => LeanProofs.IPRA.Foundations.MaximalContexts.item

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem separate (I L x y u w : PTm n) :
    Γ ⊢[PRAAx] I * (x + u) + L * (y + w) ≐
      (I * x + L * y) + (I * u + L * w) := by ipra_ring

theorem charge_one (C N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] TerminalJetChain.charge C (pointPowers N i one) N ≐ entry C i :=
  (charge_point _ _ _ _ hi).eqTrans (one_mul _)

variable {M : PRAModel} {v : M.V} (a : FamilyNetwork 1)

def mixedGrade (D I s u C g j i : PTm 1) :=
  outerGrade a.p a.degree a.S a.m a.J a.N a.directions a.marks a.counts a.forward a.inverse
    a.edges a.r s (partner a u s) (succ g) C j i D I

def mixedUsage (b s u C g j i : PTm 1) :=
  mixed a.Q b s (partner a u s) i C a.N g j

theorem mixed_bound (b D I s u C g j i : PTm 1)
    (hb : le b a.N ∈ theory M v) (perm : a.permutation ∈ theory M v)
    (hs : lt s a.Q ∈ theory M v) (hu : lt u a.r ∈ theory M v)
    (hg : lt (succ g) b ∈ theory M v) (hj : lt j (succ g) ∈ theory M v)
    (hi : lt i b ∈ theory M v) (active : placed b C a.N (theory M v)) :
    le (mixedGrade a D I s u C g j i)
      (TerminalJetChain.charge (common a b D I) (mixedUsage a b s u C g j i) (slotCount a.Q b))
      ∈ theory M v := by
  let t := partner a u s
  have ends := of_derivation (ipra_uses [perm, hs, hu]) (both_ends a s u Prf.hyp0 Prf.hyp1 Prf.hyp2)
  have hm := of_derivation (ipra_uses [ends]) Prf.hyp0.andE₂.andE₁
  have d := cross_bound (M := M) (v := v) patternBody sourceHeightBody sourceChargeBody
    (slotCount a.Q b) (common a b D I) (patternData a.Q b s i C) I (pw a.p a.J * D)
    (heightData a s t C i) (chargeData a s t C i) a.N
    (fun h hh => height_bound a b D I s t C i h hb hs hi hh hm active)
  have q := ipra_uses [d, hb, hg, hj, hi, ends]
  have r := ctx q 5
  have pay := direction_le a b (opposite a) D I t s g j i (ctx q 1) r.andE₁
    (ctx q 2) (ctx q 3) (ctx q 4) r.andE₂.andE₂
  have one := charge_one (common a b D I) (slotCount a.Q b) (index b t g j i)
    (column_slot_lt _ _ _ _ _ _ r.andE₁ (ctx q 2) (ctx q 3) (ctx q 4))
  exact of_derivation q (le_congr (separate _ _ _ _ _ _).eqSymm
    (charge_merge _ _ _ _).eqSymm (Common.add_le_add (ctx q 0)
      (le_congr (.eqRefl _) one.eqSymm pay)))

#print axioms separate
#print axioms charge_one
#print axioms mixed_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
