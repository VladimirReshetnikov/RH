import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueUnit
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueTranslation

/-! # Translate a nonzero linear form by a prescribed residue

The vector with value one is obtained by bounded search and
normalization. Use a multiple of it for each translation. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GRH (rem_mul_congr rem_add_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L : PTm 2} {q k z i j a : PTm n}

def additiveAt (L : PTm 2) (q k z i : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶
    rem (inst2 L (plusVec (Syn.shift q) (Syn.shift k) (Syn.shift i) (var 0))
      (Syn.shift z)) (Syn.shift q) ≐
      rem (inst2 L (Syn.shift i) (Syn.shift z) + inst2 L (var 0) (Syn.shift z)) (Syn.shift q))

def linearForm (L : PTm 2) (q k z : PTm n) :=
  scalarForm L q k z ⋏ Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶
    additiveAt L (Syn.shift q) (Syn.shift k) (Syn.shift z) (var 0))

ipra_subst additiveAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst linearForm [Syn.shift_subst,Syn.subst_shift]

theorem additive_at (h : Γ ⊢[PRAAx] linearForm L q k z)
    (hi : Γ ⊢[PRAAx] lt i (pw q k)) (hj : Γ ⊢[PRAAx] lt j (pw q k)) :
    Γ ⊢[PRAAx] rem (inst2 L (plusVec q k i j) z) q ≐
      rem (inst2 L i z + inst2 L j z) q := by
  have row : Γ ⊢[PRAAx] additiveAt L q k z i := by
    ipra_elim h.andE₂ at i with [hi] using [subst_additiveAt]
  ipra_elim row at j with [hj] using [additiveAt,subst_plusVec]

def stepVec (L : PTm 2) (q k z a : PTm n) := scaled q k (unitVector L q k z) a

ipra_subst stepVec [subst_scaled,subst_unitVector]

theorem step_value (hp : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] scalarForm L q k z)
    (nz : Γ ⊢[PRAAx] neg (zeroForm L (pw q k) q z)) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] rem (inst2 L (stepVec L q k z a) z) q ≐ rem a q := by
  have u := unitVector_spec hp h nz
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  have e := u.andE₂.eqTrans (Division.div_mod_of_lt pos hp.andE₁).andE₂.eqSymm
  exact (scalar_at h u.andE₁ ha).eqTrans ((rem_mul_congr pos (.eqRefl (rem a q)) e).eqTrans
    (congrAp2 remF (show Γ ⊢[PRAAx] a * one ≐ a by ipra_ring) (.eqRefl q)))

theorem translate_value (hp : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] linearForm L q k z)
    (nz : Γ ⊢[PRAAx] neg (zeroForm L (pw q k) q z))
    (ha : Γ ⊢[PRAAx] lt a q) (hi : Γ ⊢[PRAAx] lt i (pw q k)) :
    Γ ⊢[PRAAx] rem (inst2 L (plusVec q k i (stepVec L q k z a)) z) q ≐
      rem (inst2 L i z + a) q := by
  have hq := le_trans Common.one_le_two hp.andE₁
  exact (additive_at h hi (scaled_lt _ _ _ hq)).eqTrans
    (rem_add_congr (Common.pos_of_one_le hq) (.eqRefl _) (step_value hp h.andE₁ nz ha))

#print axioms translate_value

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
