import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalKernel

/-! The remaining exactness statement im Aᵗ = ker Bᵗ. A row
annihilating B kills every vector in ker A via its explicit
preimage. Applying this to the sparse tests recovers a multiple
of one row of A, hence an actual preimage under Aᵗ. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalDual

open_ipra
open SpreadNeighborGenerator (payload subst_payload position subst_position inside)
open SpreadNeighborNormalMatrix (A B marked axis generated vector)
open SpreadNeighborNormalKernel (lift load amount preimage)
open SpreadNeighborMatrix (transpose pivotRow subst_pivotRow)
open SpreadNeighborRebase (killed image input subst_input image_cyclic applied subst_applied)
open SpreadNeighborAdjunction (orthogonal subst_orthogonal zero_image)
open SpreadNeighborKernel (annihilates subst_annihilates)
open SpreadNeighborTest (test data detects subst_data)
open SpreadNeighborReflexive (coefficient double_annihilator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem included (v w : PTm 2) (p i x y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    let z := payload p i x
    Γ ⊢[PRAAx] orthogonal (image (A v) w) (B v) p i (input i z y) z := by
  dsimp only
  ipra_enter [hk] with [hp] using [Fermat.subst_prime,subst_payload,subst_input,subst_annihilates]
  let z := payload (Syn.shift p) (Syn.shift i) (Syn.shift x)
  have r := image_cyclic (A v) (marked v) (axis v) w (Syn.shift p) (Syn.shift i) z z
    (Syn.shift y) hp (generated v _ _ _)
  have h := SpreadNeighborNormalProducts.AB v (Syn.shift p) (Syn.shift i) (Syn.shift x)
    (position (marked v) (Syn.shift p) (Syn.shift i) z) (var 0) hp (inside (marked v) (Syn.shift p) (Syn.shift i) z)
  exact SpreadNeighborLocalMap.change hp.andE₁ h r

theorem annihilator (v u w : PTm 2) (p i x y b : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hu : Γ ⊢[PRAAx] orthogonal u (B v) p i y (payload p i x))
    (hw : Γ ⊢[PRAAx] killed (A v) w p i (payload p i x) b) :
    Γ ⊢[PRAAx] annihilates u w p i y b := by
  let z := payload p i x
  let r := load p z b (amount v w p i x b)
  have a := zero_image u (B v) (lift (vector v) w) p i y z r hp.andE₁ hu
  refine SpreadNeighborLocalMap.change (a := one) hp.andE₁ a ?_
  unfold r z
  ipra_enter [hk] with [hp,hw] using [Fermat.subst_prime,subst_payload,subst_input,
    SpreadNeighborNormalKernel.subst_load,SpreadNeighborNormalKernel.subst_amount,
    SpreadNeighborRebase.subst_killed]
  ipra_rw [one_mul]
  exact (preimage v w _ _ _ _ _ hp hw hk).eqSymm

theorem detects_row (v u : PTm 2) (p i x y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] orthogonal u (B v) p i y (payload p i x)) :
    let z := payload p i x
    Γ ⊢[PRAAx] detects (transpose (A v)) u p i (pivotRow (marked v) p i z z) y := by
  dsimp only
  ipra_enter [hw] with [hp,h] using [Fermat.subst_prime,subst_payload,subst_orthogonal,
    subst_pivotRow,subst_annihilates]
  exact annihilator v u test _ _ _ _ _ hp h (SpreadNeighborRebase.kills (A v) (marked v)
    (axis v) test _ _ _ _ _ hp (generated v _ _ _) hw)

def inverseInput (v u : PTm 2) (p i x y : PTm n) :=
  let z := payload p i x
  let j := position (marked v) p i z
  data (coefficient (transpose (A v)) u p i (pivotRow (marked v) p i z z) y) j zero j

theorem lift_at (v u : PTm 2) (p i x y k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] orthogonal u (B v) p i y (payload p i x)) (hk : Γ ⊢[PRAAx] lt k (succ i)) :
    Γ ⊢[PRAAx] applied (A v) test p i (payload p i x) (inverseInput v u p i x y) k ≐
      rem (inst2 u k y) (p*p) := by
  have c := double_annihilator _ _ _ _ _ _ hp (detects_row v u _ _ _ _ hp h)
  have r := SpreadNeighborRebase.cyclic_image (A v) (marked v) u _ _ _ _ _ _ c
  apply Prf.eqSymm
  dsimp only [inverseInput]
  ipra_elim r at k with [hk] using [subst_data,subst_applied]

#print axioms included
#print axioms lift_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalDual
