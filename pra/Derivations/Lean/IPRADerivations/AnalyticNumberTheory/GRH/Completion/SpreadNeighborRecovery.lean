import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRecord

/-! Equal packed labels determine both components of the reverse
local relation in the chosen bases at every split place. The
second implication constructs an input with the same image, so
it can be used in either direction without a choice principle. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRecovery

open_ipra
open SpreadNeighborMatrix (columns transpose)
open SpreadNeighborRecord (record transport address ratio)
open SpreadNeighborPlaces (multiple)
open SpreadNeighborRebase (killed image input applied)
open SpreadNeighborGenerator (position)
open SpreadNeighborReverse (multiplier)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compose (r s u : PTm 2) (p i x y z a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] multiple r s p i x y a) (g : Γ ⊢[PRAAx] multiple s u p i y z b) :
    Γ ⊢[PRAAx] multiple r u p i x z (b*a) := by
  ipra_enter [ht] with [hp]
  refine (g.allOpen.wk.impE ht).eqTrans ?_
  exact (rem_mul_congr (Common.pos_of_two_le (SpreadNeighborNormalize.two_square hp))
    (.eqRefl (rem (Syn.shift b) (Syn.shift p * Syn.shift p))) (h.allOpen.wk.impE ht)).eqTrans
      (congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl _))

theorem kernel (A v b B w c u : PTm 2) (p i f x y l z : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] record A v p i f x ≐ record B w p i f y) (hl : Γ ⊢[PRAAx] lt l f)
    (a : Γ ⊢[PRAAx] columns A v b p i (pairT l x) (pairT l x))
    (d : Γ ⊢[PRAAx] columns B w c p i (pairT l y) (pairT l y))
    (h : Γ ⊢[PRAAx] killed A u p i (pairT l x) z) :
    Γ ⊢[PRAAx] killed B u p i (pairT l y) z := by
  have key := (SpreadNeighborRebase.kernel A v b u _ _ _ _ z hp a).andE₁.impE h
  have row := transport B w A v p i f y x l hp e.eqSymm hl
  exact SpreadNeighborRebase.kills B w c u _ _ _ _ z hp d
    (SpreadNeighborSplit.vanishes _ _ _ _ _ _ _ _ _ hp.andE₁ row key)

theorem image_witness (A v b B w u : PTm 2) (p i f x y l z : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] record A v p i f x ≐ record B w p i f y) (hl : Γ ⊢[PRAAx] lt l f)
    (a : Γ ⊢[PRAAx] columns A v b p i (pairT l x) (pairT l x)) :
    let X := pairT l x
    let Y := pairT l y
    let j := position w p i Y
    let s := multiplier v u p i X z * ratio A v B w p i l x y
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
      rem (inst2 (image A u) (var 0) (Syn.shift (input i X z))) (Syn.shift p*Syn.shift p) ≐
        applied B SpreadNeighborTest.test (Syn.shift p) (Syn.shift i) (Syn.shift Y)
          (SpreadNeighborTest.data (Syn.shift s) (Syn.shift j) zero (Syn.shift j)) (var 0)) := by
  intro X Y j s
  have row := transport A v B w p i f x y l hp e hl
  have hit := SpreadNeighborRebase.image_cyclic A v b u p i X X z hp a
  exact SpreadNeighborRebase.cyclic_image B w (image A u) p i Y Y (input i X z) s
    (compose _ _ _ _ _ _ _ _ _ _ hp.andE₁ row hit)

#print axioms kernel
#print axioms image_witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRecovery
