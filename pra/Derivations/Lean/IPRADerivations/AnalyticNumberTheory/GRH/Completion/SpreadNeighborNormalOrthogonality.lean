import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalAction

/-! Each vector in the image of Bᵗ annihilates the marked
generator modulo p². The rank-one correction is a multiple
of the pivot axis, so when the original vector annihilates
the generator too, its correction belongs to the scalar
annihilator of the pivot. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalOrthogonality

open_ipra
open SpreadNeighborGenerator (payload subst_payload position subst_position inside)
open SpreadNeighborNormalMatrix (B vector)
open SpreadNeighborNormalAction (flip second second_column)
open SpreadNeighborNormalPivot (pivot)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborMatrix (transpose)
open SpreadNeighborRebase (image input image_at subst_input)
open SpreadNeighborKernel (dot body_at annihilates subst_dot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correction (v w : PTm 2) (p i x y : PTm n) :=
  dot (vector v) w i (payload p i x) y

ipra_subst correction [subst_dot,subst_payload]

theorem included (v w : PTm 2) (p i x y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] annihilates v (image (B v) w) p i x (input i (payload p i x) y) := by
  refine (congrAp2 remF (SpreadNeighborAdjunction.adjoint w (B v) v i y
    (payload p i x) x).eqSymm (.eqRefl _)).eqTrans ?_
  have e : Γ ⊢[PRAAx] ap2 (sumF zero) (succ i) zero ≐ zero := by
    apply sum_zero_of_bounded
    ipra_enter [ht]
    simp only [inst2,ConciseIPRA.PTm.subst_zero]
    exact .eqRefl _
  refine (rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le (two_square hp.andE₁)) ?_).eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_zero _))
  ipra_enter [ht] with [hp] using [Fermat.subst_prime,subst_input,subst_payload]
  ipra_rw [body_at,image_at,flip (transpose (B v)) v,second v v _ _ _ _ _ ht]
  simp only [inst2,ConciseIPRA.PTm.subst_zero]
  exact rem_mul_congr (Common.pos_of_two_le (two_square hp.andE₁)) (.eqRefl _)
    ((SpreadNeighborNormalRows.vanishes v _ _ _ _ hp ht).eqTrans (rem_zero _).eqSymm)
    |>.eqTrans (congrAp2 remF (mul_zero _) (.eqRefl _))

theorem update (u w z : PTm 2) (i j x y a c : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ i))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
      inst2 z (var 0) (Syn.shift a) ≐ inst2 w (var 0) (Syn.shift y)
        + eqb (Syn.shift j) (var 0) * Syn.shift c)) :
    Γ ⊢[PRAAx] dot u z i x a ≐ dot u w i x y + inst2 u j x * c := by
  refine .eqTrans ?_ (congrAdd (.eqRefl _) (congrMul (sum_delta u hj) (.eqRefl _)))
  unfold dot
  ipra_sum_lin on (succ i) [ht]
  rw [inst2_dB]
  ipra_rw [body_at u z,body_at u w,fst_pair,snd_pair,h.allOpen.wk.impE ht]
  simp only [Syn.shift]
  ipra_ring

theorem divides (v w : PTm 2) (p i x y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] annihilates v w p i x y) :
    Γ ⊢[PRAAx] dvd (p*p) (pivot v p i x * correction v w p i x y) := by
  have r := included v w p i x y hp
  have e : Γ ⊢[PRAAx] dot v (image (B v) w) i x (input i (payload p i x) y) ≐
      dot v w i x y + pivot v p i x * correction v w p i x y := by
    refine update _ _ _ _ _ _ _ _ _ (inside v p i x) ?_
    ipra_enter [ht] using [subst_input,subst_payload,subst_position,subst_correction]
    exact (image_at _ _ _ _ _ _).eqTrans (second_column v w _ _ _ _ _ ht)
  have pos := Common.pos_of_two_le (two_square hp.andE₁)
  refine (congrAp2 remF (zero_add _).eqSymm (.eqRefl _)).eqTrans ?_
  exact (rem_add_congr pos ((rem_zero _).eqTrans h.eqSymm) (.eqRefl _)).eqTrans
    ((congrAp2 remF e.eqSymm (.eqRefl _)).eqTrans r)

#print axioms included
#print axioms divides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalOrthogonality
