import IPRADerivations.Combinatorics.WeightedTests.SpreadFirstBlock
import IPRADerivations.Combinatorics.WeightedTests.SpreadImageLabels

/-! # The open mask vanishes on a list with zero first pairing -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open ResiduePivot (matrixMask scaled)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B L : PTm 2} {q d M s i j z ρ R N x : PTm n}

def zeroList (A B L : PTm 2) (q d j z R N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    value A B (Syn.shift q) (Syn.shift d) zero
      (inst2 (Listing.load L) (var 0) (Listing.data (Syn.shift R) (Syn.shift N) (Syn.shift x)))
      (Syn.shift j) (space (Syn.shift q) (Syn.shift d) (Syn.shift z)) one one ≐ zero)

ipra_subst zeroList [Syn.shift_subst,Syn.subst_shift]

theorem zeroList_at (h : Γ ⊢[PRAAx] zeroList A B L q d j z R N x) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] value A B q d zero (inst2 (Listing.load L) i (Listing.data R N x)) j (space q d z) one one ≐ zero := by
  ipra_elim h at i with [hi] using [zeroList,subst_value,subst_inst2,subst_space,Listing.subst_data]

theorem zero_of_hit (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] zeroList A B L q d j z R N x)
    (yes : Γ ⊢[PRAAx] Listing.hit L s (Listing.data R N x) ≐ one) :
    Γ ⊢[PRAAx] value A B q d zero s j (space q d z) one one ≐ zero := by
  have e := zeroList_at h (Listing.save_lt L s N x hR)
  unfold Listing.hit at yes
  ipra_rw [Common.eq_of_eqb yes] at e using [subst_value]
  exact e

theorem open_le_unlisted (s M : PTm n)
    (hp : Γ ⊢[PRAAx] prime q) (hd : Γ ⊢[PRAAx] le one d)
    (hρ : Γ ⊢[PRAAx] le one ρ) (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] zeroList A B L q d j z R N x) :
    let t := atPlace j M (state q d M (space q d z)) (window q ρ (Listing.data R N x))
    Γ ⊢[PRAAx] le (inst2 (remainder (matrixMask (rows (productRows A B)) readField readCount)) s t)
      (monus one (Listing.hit L s (Listing.data R N x))) := by
  intro t
  ipra_rcases Common.eqb_zero_or_one (inst2 (Listing.load L) (inst2 (Listing.save L) s (Listing.data R N x))
    (Listing.data R N x)) s as no | yes with [hp,hd,hρ,hR,h]
  · change _ ⊢[PRAAx] Listing.hit L s (Listing.data R N x) ≐ zero at no
    ipra_rw [no,monus_zero]
    rw [show ∀ (K : PTm 2), inst2 (remainder K) s t = monus one (inst2 K s t) by
      simp [inst2,remainder]]
    exact Common.monus_le_self _ _
  · have e := closed_of_first_zero hp hd hρ (zero_of_hit hR h yes) M (Listing.data R N x)
    exact le_congr e.eqSymm (.eqRefl _) (zero_le _)

#print axioms zero_of_hit
#print axioms open_le_unlisted

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
