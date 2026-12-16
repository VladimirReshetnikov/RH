import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurGroup

/-! # Exact natural weights for frame shares

Omit the current divisor from the product defining the common denominator.
Multiplication by that divisor then recovers the scaled cutoff exactly. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shareData (N z a h v y : PTm n) := pairT y (groupData N z a h v)

ipra_subst shareData [subst_groupData]

def shareTerm (tag addr frame V K : PTm 2) (i N z a h v y : PTm n) :=
  inst2 V i v * inst2 K (inst2 addr i a) y *
    inst2 (reciprocal (groupDivisor tag addr frame V)) i (pairT N (groupData N z a h v))

ipra_subst shareTerm [subst_groupData]

def shareWeight (tag addr frame V K : PTm 2) : PTm 2 :=
  let y := fstT (var (n := 2) 1)
  let N := fstT (sndT (var 1))
  let u := sndT (sndT (var 1))
  let z := fstT u
  let a := fstT (sndT u)
  let h := fstT (sndT (sndT u))
  let v := sndT (sndT (sndT u))
  shareTerm tag addr frame V K (var 0) N z a h v y

theorem shareWeight_at (tag addr frame V K : PTm 2) (i N z a h v y : PTm n) :
    Γ ⊢[PRAAx] inst2 (shareWeight tag addr frame V K) i (shareData N z a h v y) ≐
      shareTerm tag addr frame V K i N z a h v y := by
  ipra_eval [shareWeight,shareData,groupData,subst_shareTerm]

theorem share_exact (tag addr frame V K : PTm 2) (z a h v y : PTm n) {i N : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] positive (portion tag addr frame V N (inst2 tag i z) (inst2 addr i a)
      (inst2 frame i h) z a h v) * inst2 (shareWeight tag addr frame V K) i (shareData N z a h v y) ≐
      shareDen tag addr frame V N z a h v * inst2 K (inst2 addr i a) y * inst2 V i v := by
  unfold shareDen
  ipra_rw [shareWeight_at,reciprocal_mul _ _ hi,groupDivisor_at]
  unfold shareTerm
  ipra_ring

theorem normalized_shares (tag addr frame V K : PTm 2) (N z a h v y : PTm n) :
    let W := shareWeight tag addr frame V K
    let x := shareData N z a h v y
    let P := shareDen tag addr frame V N z a h v
    Γ ⊢[PRAAx] le one P ⋏ shares tag addr frame W V K N z a h x v y one P := by
  dsimp only
  refine .andI (shareDen_pos _ _ _ _ _ _ _ _ _) ?_
  unfold shares
  ipra_enter [hi] using [subst_share,subst_shareData,subst_shareDen]
  unfold share
  dsimp only
  ipra_rw [one_mul]
  exact le_congr (.eqRefl _) (share_exact tag addr frame V K _ _ _ _ _ hi) (le_refl _)

#print axioms share_exact
#print axioms normalized_shares

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
