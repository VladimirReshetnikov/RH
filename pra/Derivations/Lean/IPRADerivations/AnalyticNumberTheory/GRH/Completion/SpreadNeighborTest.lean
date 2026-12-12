import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPlaces
import IPRADerivations.Core.Fubini

/-! Two-coordinate tests of orthogonality. Over the ring of
integers modulo p² use (p²−1)·b in the second coordinate. This
permits a completely natural-valued input and tests a congruence
between two multiples even if the two indices coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTest

open_ipra
open SpreadNeighborKernel (dot body_at annihilates subst_annihilates)
open SpreadNeighborNormalize (two_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test : PTm 2 :=
  fstT (fstT (var 1))*eqb (sndT (fstT (var 1))) (var 0) +
    fstT (sndT (var 1))*eqb (sndT (sndT (var 1))) (var 0)

def data (a t b j : PTm n) := pairT (pairT a t) (pairT b j)

def detects (v w : PTm 2) (p i x y : PTm n) :=
  Fm.all (annihilates v test (Syn.shift p) (Syn.shift i) (Syn.shift x) (var 0) ⟶
    annihilates w test (Syn.shift p) (Syn.shift i) (Syn.shift y) (var 0))

ipra_subst data
ipra_subst detects [Syn.subst_shift,Syn.shift_subst,subst_annihilates]

theorem test_at (a t b j u : PTm n) :
    Γ ⊢[PRAAx] inst2 test u (data a t b j) ≐ a*eqb t u + b*eqb j u := by
  ipra_eval [test,data]

theorem dot_at (v : PTm 2) (i x a t b j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) (hj : Γ ⊢[PRAAx] lt j (succ i)) :
    Γ ⊢[PRAAx] dot v test i x (data a t b j) ≐ a*inst2 v t x + b*inst2 v j x := by
  refine .eqTrans ?_ (congrAdd (congrMul (.eqRefl a) (sum_delta v ht))
    (congrMul (.eqRefl b) (sum_delta v hj)))
  unfold dot
  ipra_sum_lin on (succ i) [hu] using [subst_data]
  rw [inst2_dB,inst2_dB]
  ipra_rw* [body_at,test_at,fst_pair,snd_pair]
  ipra_ring

theorem difference {B x y : PTm n} (hB : Γ ⊢[PRAAx] le two B)
    (e : Γ ⊢[PRAAx] rem x B ≐ rem y B) :
    Γ ⊢[PRAAx] rem (x + pred B*y) B ≐ zero := by
  have pos := Common.pos_of_two_le hB
  refine (rem_add_congr pos e (.eqRefl _)).eqTrans ?_
  refine (congrAp2 remF (show Γ ⊢[PRAAx] y+pred B*y ≐ zero+B*y from ?_) (.eqRefl _)).eqTrans
    ((rem_add_mul' pos).eqTrans (rem_zero B))
  ipra_rw [pos,pred_succ]
  ipra_ring

theorem restore {B x y : PTm n} (hB : Γ ⊢[PRAAx] le two B)
    (e : Γ ⊢[PRAAx] rem (x+pred B*y) B ≐ zero) :
    Γ ⊢[PRAAx] rem x B ≐ rem y B := by
  have pos := Common.pos_of_two_le hB
  refine (rem_add_mul' (x := x) (q := y) pos).eqSymm.eqTrans ?_
  refine (congrAp2 remF (show Γ ⊢[PRAAx] x+B*y ≐ x+pred B*y+y from ?_) (.eqRefl _)).eqTrans
    ((rem_add_congr pos (e.eqTrans (rem_zero B).eqSymm) (.eqRefl _)).eqTrans
      (congrAp2 remF (zero_add _) (.eqRefl _)))
  ipra_rw [pos,pred_succ]
  ipra_ring

theorem compare (v w : PTm 2) (p i x y a t b j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] detects v w p i x y)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) (hj : Γ ⊢[PRAAx] lt j (succ i))
    (e : Γ ⊢[PRAAx] rem (a*inst2 v t x) (p*p) ≐ rem (b*inst2 v j x) (p*p)) :
    Γ ⊢[PRAAx] rem (a*inst2 w t y) (p*p) ≐ rem (b*inst2 w j y) (p*p) := by
  have hq := two_square hp
  have vanish : Γ ⊢[PRAAx] annihilates v test p i x (data a t (pred (p*p)*b) j) := by
    unfold annihilates
    ipra_rw [dot_at v _ _ _ _ _ _ ht hj,mul_assoc (pred (p*p)) b]
    exact difference hq e
  have r : Γ ⊢[PRAAx] annihilates w test p i y (data a t (pred (p*p)*b) j) := by
    ipra_elim h at (data a t (pred (p*p)*b) j) with [vanish] using [detects,subst_annihilates]
  unfold annihilates at r
  ipra_rw [dot_at w _ _ _ _ _ _ ht hj,mul_assoc (pred (p*p)) b] at r
  exact restore hq r

#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTest
