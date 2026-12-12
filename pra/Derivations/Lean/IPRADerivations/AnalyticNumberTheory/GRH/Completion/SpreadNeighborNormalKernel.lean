import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalLift

/-! Exactness at the first coordinate: im B = ker A over ℤ/p².
The reverse inclusion gives an explicit preimage for each vector,
using its pivot coordinate and the scalar ideal calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalKernel

open_ipra
open SpreadNeighborGenerator (payload subst_payload position subst_position inside)
open SpreadNeighborNormalMatrix
open SpreadNeighborNormalRows (at_pivot)
open SpreadNeighborNormalPivot (pivot period positive)
open SpreadNeighborIdeal (witness)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborMatrix (transpose)
open SpreadNeighborRebase (killed image input image_at)
open SpreadNeighborAdjunction (zero_image)
open SpreadNeighborKernel (annihilates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amount (v w : PTm 2) (p i x y : PTm n) :=
  witness (pivot v p i x) (p*p) (inst2 w (position v p i x) y)

def load (p z y a : PTm n) := pairT y (pairT (pred (p*p)) (pairT a z))

def lift (c w : PTm 2) : PTm 2 :=
  inst2 w (var 0) (fstT (var 1)) + fstT (sndT (var 1)) *
    (inst2 c (var 0) (sndT (sndT (sndT (var 1)))) * fstT (sndT (sndT (var 1))))

ipra_subst amount [SpreadNeighborIdeal.subst_witness,SpreadNeighborNormalPivot.subst_pivot,subst_position]
ipra_subst load

theorem lift_at (c w : PTm 2) (p z y a t : PTm n) :
    Γ ⊢[PRAAx] inst2 (lift c w) t (load p z y a) ≐ inst2 w t y + pred (p*p)*(inst2 c t z*a) := by
  change Γ ⊢[PRAAx] Syn.subst ![t,load p z y a] (lift c w) ≐ _
  simp only [lift,subst_inst2,subst_fstT,subst_sndT,PTm.subst_mul,PTm.subst_add,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold load
  ipra_rw* [fst_pair,snd_pair]

theorem included (v w : PTm 2) (p i x y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] killed (A v) (image (transpose (B v)) w) p i (payload p i x)
      (input i (payload p i x) y) := by
  have a := (SpreadNeighborNormalProducts.normal v w w w w p i x hp).andE₂
  ipra_enter [ht] with [hp] using [Fermat.subst_prime,subst_payload,SpreadNeighborRebase.subst_input,
    SpreadNeighborKernel.subst_annihilates]
  have b := a.allOpen.wk.impE ht
  simp only [Syn.shift,subst_payload] at b
  exact zero_image _ _ _ _ _ _ _ _ hp.andE₁ b

theorem pivot_factor (v w : PTm 2) (p i x y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] killed (A v) w p i (payload p i x) y) :
    Γ ⊢[PRAAx] inst2 w (position v p i x) y ≐ period v p i x * amount v w p i x y := by
  let j := position v p i x
  have hj := inside (Γ := Γ) v p i x
  have eq : Γ ⊢[PRAAx] annihilates (transpose (A v)) w p i (pairT j (payload p i x)) y := by
    ipra_elim h at j with [hj] using [killed,SpreadNeighborKernel.subst_annihilates]
  have r := SpreadNeighborLocalMap.symmetry eq
  unfold annihilates at r
  ipra_rw [SpreadNeighborNormalAction.first] at r
  exact SpreadNeighborIdeal.generate (Common.pos_of_two_le (two_square hp.andE₁)) r

theorem correction_at (v w : PTm 2) (p i x y a t : PTm n) :
    Γ ⊢[PRAAx] inst2 (lift (vector v) w) t (load p (payload p i x) y a) ≐
      inst2 w t y + pred (p*p)*(SpreadNeighborNormalRows.correction v p i x t*a) :=
  (lift_at _ _ _ _ _ _ _).eqTrans (congrAdd (.eqRefl _) (congrMul (.eqRefl _)
    (congrMul (vector_at v p i x t) (.eqRefl _))))

theorem adjustment (v w : PTm 2) (p i x y t a : PTm n) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    let z := payload p i x
    let b := load p z y a
    let c := SpreadNeighborNormalRows.correction v p i x t
    Γ ⊢[PRAAx] inst2 (image (transpose (B v)) (lift (vector v) w)) t (input i z b) ≐
      inst2 w t y + pred (p*p)*(c*a) +
        c*(inst2 w (position v p i x) y + pred (p*p)*(pred (period v p i x)*a)) := by
  intro z b c
  refine (image_at _ _ _ _ _ _).eqTrans ((SpreadNeighborNormalAction.flip _ _ _ _ _).eqTrans
    ((SpreadNeighborNormalAction.second v (lift (vector v) w) p i x t b ht).eqTrans ?_))
  refine congrAdd (correction_at v w p i x y a t) (congrMul (.eqRefl c) ?_)
  exact (correction_at v w p i x y a (position v p i x)).eqTrans (congrAdd (.eqRefl _)
    (congrMul (.eqRefl _) (congrMul (at_pivot v p i x) (.eqRefl a))))

theorem preimage (v w : PTm 2) (p i x y t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] killed (A v) w p i (payload p i x) y) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    let z := payload p i x
    let b := load p z y (amount v w p i x y)
    Γ ⊢[PRAAx] rem (inst2 (image (transpose (B v)) (lift (vector v) w)) t (input i z b)) (p*p) ≐
      rem (inst2 w t y) (p*p) :=
  (congrAp2 remF (adjustment v w p i x y t (amount v w p i x y) ht) (.eqRefl _)).eqTrans
    (SpreadNeighborNormalLift.forward (inst2 w t y) (SpreadNeighborNormalRows.correction v p i x t)
      (Common.pos_of_two_le (two_square hp.andE₁)) (positive v p i x hp.andE₁)
      (pivot_factor v w p i x y hp h))

#print axioms included
#print axioms preimage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalKernel
