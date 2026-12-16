import IPRADerivations.Combinatorics.WeightedTests.SpreadResiduePivot
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueShift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.Core.Search

/-! # Computing a vector on which a nonzero modular form takes value one

Find the first input with nonzero residue and multiply that input
by the inverse of its value. Only scalar homogeneity is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.Search (mu search_spec search_found)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse
  subst_primePowerInverse prime_power_inverse_lt prime_power_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarAt (L : PTm 2) (q k z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶
    rem (inst2 L (scaled (Syn.shift q) (Syn.shift k) (Syn.shift i) (var 0))
      (Syn.shift z)) (Syn.shift q) ≐
    rem (var 0*inst2 L (Syn.shift i) (Syn.shift z)) (Syn.shift q))

def scalarForm (L : PTm 2) (q k z : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶
    scalarAt L (Syn.shift q) (Syn.shift k) (Syn.shift z) (var 0))

ipra_subst scalarAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst scalarForm [Syn.shift_subst,Syn.subst_shift]

theorem scalar_at {L : PTm 2} {q k z i a : PTm n}
    (h : Γ ⊢[PRAAx] scalarForm L q k z)
    (hi : Γ ⊢[PRAAx] lt i (pw q k)) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] rem (inst2 L (scaled q k i a) z) q ≐ rem (a*inst2 L i z) q := by
  have row : Γ ⊢[PRAAx] scalarAt L q k z i := by
    ipra_elim h at i with [hi] using [scalarForm,subst_scalarAt]
  ipra_elim row at a with [ha] using [scalarAt,subst_scaled]

def valueTest (L : PTm 2) : PTm 2 :=
  eqb (rem (inst2 L (var 0) (sndT (var 1))) (fstT (var 1))) zero

def nonzeroInput (L : PTm 2) (q k z : PTm n) :=
  mu (valueTest L) (pw q k) (pairT q z)

def unitVector (L : PTm 2) (q k z : PTm n) :=
  let i := nonzeroInput L q k z
  scaled q k i (primePowerInverse q one (inst2 L i z))

ipra_subst nonzeroInput [mu]
ipra_subst unitVector [subst_scaled,subst_primePowerInverse]

theorem valueTest_at (L : PTm 2) (i q z : PTm n) :
    Γ ⊢[PRAAx] inst2 (valueTest L) i (pairT q z) ≐ eqb (rem (inst2 L i z) q) zero := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT q z] (valueTest L) ≐ _
  simp only [valueTest,subst_eqb,subst_ap2,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero]
  ipra_pair_simp using [subst_eqb,subst_ap2,subst_inst2]

private theorem zero_of_last {L : PTm 2} {q k z : PTm n}
    (last : Γ ⊢[PRAAx] le (pw q k) (nonzeroInput L q k z)) :
    Γ ⊢[PRAAx] zeroForm L (pw q k) q z := by
  unfold zeroForm
  ipra_enter [hi] with [last] using [subst_nonzeroInput,subst_inst2]
  ipra_rcases eq_or_ne (rem (inst2 L (var 0) (Syn.shift z)) (Syn.shift q)) zero as e | e with [hi,last]
  · exact e
  have found := search_found ((valueTest_at _ _ _ _).eqTrans (eqb_of_ne e)) hi
  exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le found.andE₁ last))

theorem nonzeroInput_spec {L : PTm 2} {q k z : PTm n}
    (nz : Γ ⊢[PRAAx] neg (zeroForm L (pw q k) q z)) :
    let i := nonzeroInput L q k z
    Γ ⊢[PRAAx] lt i (pw q k) ⋏ neg (rem (inst2 L i z) q ≐ zero) := by
  intro i
  have hi : Γ ⊢[PRAAx] lt i (pw q k) :=
    .orE (lt_or_le _ _) .hyp0 (.botE _ (nz.wk.impE (zero_of_last .hyp0)))
  have eq := (search_spec (f := valueTest L) (pw q k) zero (pairT q z)).andE₂.andE₁.impE hi
  refine .andI hi (.impI ?_)
  have e := (eq.wk.eqSymm.eqTrans (valueTest_at L i q z)).eqTrans (eqb_of_eq Prf.hyp0)
  exact succ_ne_zero' _ e.eqSymm

theorem unitVector_spec {L : PTm 2} {q k z : PTm n}
    (hp : Γ ⊢[PRAAx] prime q) (h : Γ ⊢[PRAAx] scalarForm L q k z)
    (nz : Γ ⊢[PRAAx] neg (zeroForm L (pw q k) q z)) :
    Γ ⊢[PRAAx] lt (unitVector L q k z) (pw q k) ⋏ rem (inst2 L (unitVector L q k z) z) q ≐ one := by
  let i := nonzeroInput L q k z
  have hit := nonzeroInput_spec nz
  have ha := lt_congr (.eqRefl _) (Common.pw_one q)
    (prime_power_inverse_lt q one (inst2 L i z) hp (le_refl one))
  refine .andI (scaled_lt _ _ _ (le_trans Common.one_le_two hp.andE₁))
    ((scalar_at h hit.andE₁ ha).eqTrans ?_)
  exact (congrAp2 remF (.eqRefl _) (Common.pw_one q).eqSymm).eqTrans
    (prime_power_inverse q one (inst2 L i z) hp (le_refl one) hit.andE₂)

#print axioms nonzeroInput_spec
#print axioms unitVector_spec

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
