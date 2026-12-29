import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockTransport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearDegree
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMoveTransport
import IPRADerivations.Core.Conjunction

/-! # Comparing shear moves in two local frames

A transition G from the second frame to the first acts on the right
through its bottom block. Its inverse F acts on the left through the
top block. The intertwining law for G suffices for both actions. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matMul identityMat)
open RationalMatrixValuation (modAt)
open RationalSlicedFrame (plane respects)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p k m b c r t e i A l j P B C D U X Y Z V F G K L : PTm n}

def frameComparison (M b r c t W T W' T' H J H' J' : PTm n) :=
  le two M ⋏
    mul M b c b H' H ≐ unit M b ⋏ mul M c b c H H' ≐ unit M c ⋏
    mul M r t r J J' ≐ unit M r ⋏ mul M t r t J' J ≐ unit M t ⋏
    mul M c b b H W ≐ mul M c c b W' H ⋏ mul M r r t T J ≐ mul M r t t J T'

ipra_subst frameComparison [subst_mul,subst_unit]

theorem packedBlock_comparison (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (y : Γ ⊢[PRAAx] plane p l j P m c t X Y Z V)
    (g : Γ ⊢[PRAAx] respects p k m r c U X G)
    (f : Γ ⊢[PRAAx] respects p k m t b V B F)
    (left : Γ ⊢[PRAAx] respects p k m r b U B K)
    (right : Γ ⊢[PRAAx] respects p k m t c V X L)
    (gf : Γ ⊢[PRAAx] modAt p k (matMul G F m m m) (identityMat m) m m)
    (fg : Γ ⊢[PRAAx] modAt p k (matMul F G m m m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul K G m m m) (matMul G L m m m) m m) :
    Γ ⊢[PRAAx] frameComparison (pw p k) b r c t
      (packedBlock p k C B K m b b) (packedBlock p k U D K m r r)
      (packedBlock p k Y X L m c c) (packedBlock p k V Z L m t t)
      (packedBlock p k Y B F m c b) (packedBlock p k U Z G m r t)
      (packedBlock p k C X G m b c) (packedBlock p k V D F m t r) := by
  have hm := le_trans hp.andE₁ (le_base_pw hk)
  have a := packedBlock_inverse hp hk x y g f gf
  have d := packedBlock_inverse hp hk y x f g fg
  have w := packedBlock_intertwining hp x y g left right act
  have rev := rectangular_inverse_intertwines hm d.andE₁ a.andE₁ w.andE₁.eqSymm
  exact ipra_and [hm,a.andE₁,d.andE₁,a.andE₂,d.andE₂,rev.eqSymm,w.andE₂]

variable {M q h W T W' T' H J H' J' R z : PTm n}

theorem frameComparison_reverse
    (cmp : Γ ⊢[PRAAx] frameComparison M b r c t W T W' T' H J H' J') :
    Γ ⊢[PRAAx] frameComparison M c t b r W' T' W T H' J' H J := by
  unfold frameComparison at cmp
  ipra_obtain ⟨hm,hh,hh',jj,jj',hw,tj⟩ := cmp
  exact ipra_and [hm,hh',hh,jj',jj,(rectangular_inverse_intertwines hm hh hh' hw).eqSymm,
    rectangular_inverse_intertwines hm jj' jj tj.eqSymm]

theorem frameComparison_degree (q : PTm n)
    (cmp : Γ ⊢[PRAAx] frameComparison M b r c t W T W' T' H J H' J') :
    Γ ⊢[PRAAx] shearDegree q M b r W T ≐ shearDegree q M c t W' T' := by
  unfold frameComparison at cmp
  ipra_obtain ⟨hm,hh,hh',jj,jj',hw,tj⟩ := cmp
  exact shearDegree_eq q hm hh hh' jj jj' hw tj

theorem frameComparison_move (hq : Γ ⊢[PRAAx] le two q) (e : Γ ⊢[PRAAx] M ≐ h*q)
    (cmp : Γ ⊢[PRAAx] frameComparison M b r c t W T W' T' H J H' J')
    (move : Γ ⊢[PRAAx] shearMove q M b r W T h R z) :
    let S := through q c b r t (changeBase M q c b H) R (changeBase M q r t J)
    Γ ⊢[PRAAx] shearMove q M c t W' T' h S (through M c b r t H z J) := by
  unfold frameComparison at cmp
  ipra_obtain ⟨hm,_,_,_,_,hw,tj⟩ := cmp
  exact shearMove_transport hm hq e hw tj move

#print axioms packedBlock_comparison
#print axioms frameComparison_reverse
#print axioms frameComparison_degree
#print axioms frameComparison_move

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
