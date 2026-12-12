import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryIntegralClocks

/-! The first real window has exactly 2^k mesh lengths. It therefore
ends at 1 + 2^k. Use k+1 as logarithmic radius without changing any
node or adding a final panel. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialProfile

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RHContourQueryIntegralClocks (profile)
open RHContourQueryReserve (cost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (k : PTm n) := succ (unit k)
def barrier (k m : PTm n) := m+binaryLength (cutoff k*num 14)
def reserve (k m : PTm n) := cost (cutoff k) (succ k) m

ipra_subst cutoff
ipra_subst barrier
ipra_subst reserve

theorem cap (k : PTm n) : Γ ⊢[PRAAx] le (cutoff k) (unit (succ k)) := by
  have h : Γ ⊢[PRAAx] le one (pw two k) := unit_positive k
  unfold cutoff unit
  ipra_rw [pw_succ two k]
  ipra_le! with [h]

theorem tail (k m : PTm n) (lower : Γ ⊢[PRAAx] le (succ (m+m)) k) :
    Γ ⊢[PRAAx] le (succ k*unit m) (cutoff k) := by
  let n := monus k (succ m)
  have he := eq_add_of_le (Γ := Γ) (show Γ ⊢[PRAAx] le (succ m) k by ipra_le! with [lower])
  have hs : Γ ⊢[PRAAx] le (succ k) (two*succ n) := by ipra_le! with [he,lower] using [n]
  have h := le_trans hs (mul_le_mul_left two (RationalClosure.succ_le_two_pow n))
  have eq : Γ ⊢[PRAAx] two*pw two n*unit m ≐ unit k :=
    (congrMul ((mul_comm _ _).eqTrans (pw_succ two n).eqSymm) (.eqRefl (unit m))).eqTrans
      ((pw_add two (succ n) m).eqSymm.eqTrans
        (congrAp2 powF ((by ipra_ring : Γ ⊢[PRAAx] succ n+m ≐ succ m+n).eqTrans he.eqSymm) (.eqRefl _)))
  exact le_trans (le_congr (.eqRefl _) eq (mul_le_mul_right _ h)) (le_succ_self _)

theorem charge (A m v : PTm n) (h : Γ ⊢[PRAAx] le (m+binaryLength A) v) :
    Γ ⊢[PRAAx] le (A*unit m) (unit v) :=
  le_trans (le_congr (mul_comm _ _) (pw_add two _ _).eqSymm
    (mul_le_mul_left (unit m) (binary_length_correct A).andE₁)) (unit_monotone h)

theorem paid (k m v P : PTm n) (lower : Γ ⊢[PRAAx] le (succ (m+m)) k)
    (hv : Γ ⊢[PRAAx] le (reserve k m) v) (three : Γ ⊢[PRAAx] le (num 3*v) P) :
    Γ ⊢[PRAAx] profile (cutoff k) (succ k) v P m (barrier k m) := by
  have vp : Γ ⊢[PRAAx] le v P := le_trans (by ipra_le!) three
  have gap := eq_add_of_le vp
  have twoV : Γ ⊢[PRAAx] le (v+v) (monus P v) := by ipra_le! with [three,gap]
  have hm : Γ ⊢[PRAAx] le m v := le_trans (by ipra_le! using [reserve,cost]) hv
  have hL : Γ ⊢[PRAAx] le (succ k) P := le_trans (by ipra_le! using [reserve,cost]) (le_trans hv vp)
  unfold profile
  ipra_split!
  · exact le_trans (show Γ ⊢[PRAAx] le (num 10) (num 16 : PTm n) by ipra_le!)
      (le_congr (pw_numeral 2 4) (.eqRefl _)
        (unit_monotone (le_trans (by ipra_le! using [reserve,cost]) hv)))
  · exact le_trans (by ipra_le!) three
  · exact twoV
  · exact le_trans hm (le_trans (le_add_right _ _) twoV)
  · exact le_trans (cap k) (unit_monotone hL)
  · exact le_trans hm vp
  · exact le_trans (unit_monotone (show Γ ⊢[PRAAx] le m k by ipra_le! with [lower])) (le_succ_self _)
  · exact tail k m lower
  · exact charge _ _ _ (le_trans (by ipra_le! using [reserve,cost]) hv)
  · exact charge _ _ _ (le_trans (by ipra_le! using [reserve,cost]) hv)
  · exact charge _ _ _ (le_trans (by ipra_le! using [reserve,cost]) hv)
  · exact charge _ _ _ (le_refl _)
  · exact le_trans (by ipra_le! using [reserve,cost,barrier]) (le_trans hv vp)

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialProfile
