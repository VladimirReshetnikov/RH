import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovJointCount

/-! One place with variable first vector. The first vector
word fixes the orbit parameters and the reference for the
covector probes. The list index itself is not part of the word. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstWord (V : PTm 2) (p N t i : PTm n) := word V p N (pairT i t)

def placeKey (V : PTm 2) (p N L t i : PTm n) := args p N L (pairT (firstWord V p N t i) t)

def placeLabel (R : PTm 3) (b V W A : PTm 2) (p r k t i : PTm n) :=
  let L := r+r
  let N := succ L+k
  let u := quo i (pw p (succ L))
  joint R b W A p r k (placeKey V p N L t u) i * pw p N + firstWord V p N t u

def placeRoom (p r k : PTm n) := room p r k * pw p (succ (r+r)+k)

ipra_subst firstWord
ipra_subst placeKey
ipra_subst placeLabel
ipra_subst placeRoom

theorem place_lt (R : PTm 3) (b V W A : PTm 2) (p r k t i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (placeLabel R b V W A p r k t i) (placeRoom p r k) :=
  Order.mul_add_lt_mul (joint_lt _ _ _ _ _ _ _ _ _ hp) (below _ _ _ _ hp)

theorem read_place (R : PTm 3) (b V W A : PTm 2) (p r k t i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let L := r+r
    let N := succ L+k
    let u := quo i (pw p (succ L))
    let a := placeLabel R b V W A p r k t i
    Γ ⊢[PRAAx] quo a (pw p N) ≐ joint R b W A p r k (placeKey V p N L t u) i ⋏
      rem a (pw p N) ≐ firstWord V p N t u := by
  intro L N u a
  have pos := pw_one_le (le_trans Common.one_le_two hp) N
  exact div_mod_unique_at (Common.pos_of_one_le pos) (congrAdd (mul_comm _ _) (.eqRefl _)) (below _ _ _ _ hp)

theorem place_collision (R : PTm 3) (b V W A : PTm 2) (p r k t i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] placeLabel R b V W A p r k t i ≐ placeLabel R b V W A p r k t j) :
    let L := r+r
    let N := succ L+k
    let x := placeKey V p N L t (quo i (pw p (succ L)))
    let y := placeKey V p N L t (quo j (pw p (succ L)))
    Γ ⊢[PRAAx] x ≐ y ⋏ joint R b W A p r k x i ≐ joint R b W A p r k x j := by
  intro L N x y
  have a := read_place R b V W A p r k t i hp
  have c := read_place R b V W A p r k t j hp
  have h := a.andE₂.eqSymm.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans c.andE₂)
  have key : Γ ⊢[PRAAx] x ≐ y := by
    unfold x y placeKey
    ipra_rw [h] using [subst_args]
  have q := a.andE₁.eqSymm.eqTrans ((congrAp2 quoF e (.eqRefl _)).eqTrans c.andE₁)
  ipra_rw [← key] at q using [subst_joint]
  exact .andI key q

theorem place_volume (p r k B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] le (pw p (succ (r+r))*B) (placeRoom p r k)) :
    let N := succ (r+r)+k
    Γ ⊢[PRAAx] le (pw p (SpreadDualVolume.upper r k)*B) (pw p (N*N)) := by
  intro N
  refine Common.mul_cancel_le (pw_one_le (le_trans Common.one_le_two hp) (succ (r+r)))
    (le_congr ?_ ?_ (mul_le_mul_left (pw p (SpreadDualVolume.upper r k)) e))
  · ipra_ring
  · unfold placeRoom room capacity N SpreadDualVolume.upper
    ipra_pow_eq

#print axioms place_collision
#print axioms place_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
