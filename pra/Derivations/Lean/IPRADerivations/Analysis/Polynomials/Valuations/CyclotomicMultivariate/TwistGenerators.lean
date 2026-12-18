import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Generators
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Twist

/-!
# Specializing a generator table with finitely many twists

Each row stores (E,i,a). The only condition on this table is the
coordinate congruence aE = eᵢ modulo pᴺ. The character takes a
nontrivial value on every such row at all the requested powers.
The resulting distance sum has the same bound for all powers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open CyclotomicPowers (argument)
open PrimePowerGauss (denom)
open RationalCyclicAction (power power_integral)
open RationalCyclotomicLattice (action subst_action valid_of_action localValue)
open RationalLatticeDivisibility (zero_inf gauge_measured)
open RationalLocalTiltingDescent (integralRect_matSub)
open RationalMatrixAlgebra
open RationalMatrixHorner.Multivariate (unitVectorMod subst_unitVectorMod)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matSub_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H s s₀ N M r L C B R i a E j G w W q : PTm n}

theorem twist_far (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hL : Γ ⊢[PRAAx] le one L) (hr : Γ ⊢[PRAAx] le r L)
    (large : Γ ⊢[PRAAx] le (orderBound p s₀ M L C (M*B)) N)
    (z : Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (e : Γ ⊢[PRAAx] unitVectorMod E s (pw p N) a i) (hi : Γ ⊢[PRAAx] lt i s) :
    let A := twist p U m H s R E
    Γ ⊢[PRAAx] neg (matEq (power A m j) (identityMat m) m m) ⋏
      valLE (localValue p U m H (argument A m j)) (valFin r L) := by
  have x := twist_integral s R E hp u
  have f := generator_le hp u dim hL hr z hj b x hi (twist_extract hp large z e hi)
  have v := valid_of_action hp u
  have y := gauge_measured v (integralRect_matSub hp (power_integral _ _ _ j hp x)
    (integralRect_identityMat p m hp))
  have k := valIsFin_of_valLE_fin f (valFin_isFin _ _)
  refine .andI (.impI ?_) f
  exact valIsFin_and_valIsInf_absurd k.wk (zero_inf v.wk y.wk
    (matEq_trans (matSub_congr_matEq Prf.hyp0 (matEq_refl _ _ _)) (matSub_self _ _ _)))

def witnesses (s q G W : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift W) ⟶
    let g := entry (Syn.shift G) (var 0)
    lt (fstT (sndT g)) (Syn.shift s) ⋏
      unitVectorMod (fstT g) (Syn.shift s) (Syn.shift q) (sndT (sndT g)) (fstT (sndT g)))
ipra_subst witnesses [subst_unitVectorMod,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem witnesses_at (g : Γ ⊢[PRAAx] witnesses s q G W) (hw : Γ ⊢[PRAAx] lt w W) :
    let y := entry G w
    Γ ⊢[PRAAx] lt (fstT (sndT y)) s ⋏ unitVectorMod (fstT y) s q (sndT (sndT y)) (fstT (sndT y)) := by
  ipra_elim g at w with [hw] using [witnesses,subst_unitVectorMod,subst_entry]

private def imageBody : PTm 2 :=
  let x := fstT (var (n := 2) 1)
  let y := sndT (var (n := 2) 1)
  let g := entry (sndT (sndT y)) (var 0)
  pairT (twist (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))
    (fstT y) (fstT (sndT y)) (fstT g)) (sndT g)

def images (p U m H s R G W : PTm n) :=
  sequence imageBody W (pairT (pairT (pairT p U) (pairT m H)) (pairT s (pairT R G)))
ipra_subst images [subst_sequence]

theorem images_at (p U m H s R G : PTm n) (hw : Γ ⊢[PRAAx] lt w W) :
    Γ ⊢[PRAAx] entry (images p U m H s R G W) w ≐
      pairT (twist p U m H s R (fstT (entry G w))) (sndT (entry G w)) := by
  refine (sequence_decode _ hw).eqTrans ?_
  ipra_eval [imageBody,subst_twist,subst_entry]

theorem image_generators (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (large : Γ ⊢[PRAAx] le (orderBound p s₀ M L C (M*B)) N)
    (z : Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R)
    (g : Γ ⊢[PRAAx] witnesses s (pw p N) G W) :
    Γ ⊢[PRAAx] generators p U m H s R (images p U m H s R G W) W := by
  unfold generators
  ipra_enter [hw] with [hp,u,large,z,g] using [subst_prime,subst_action,subst_orderBound,
    subst_uniformRoots,subst_witnesses,subst_generates,subst_entry,subst_images,pw,subst_ap2]
  have b := witnesses_at g hw
  ipra_rw [images_at _ _ _ _ _ _ _ hw] using [subst_generates]
  dsimp only [generates]
  ipra_rw [fst_pair,snd_pair] using [subst_integralRect,subst_matEq,subst_rootAt,
    RationalCyclicAction.subst_power]
  exact .andI (twist_integral _ _ _ hp u) (.andI b.andE₁ (twist_extract hp large z b.andE₂ b.andE₁))

theorem twist_sum (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hL : Γ ⊢[PRAAx] le one L) (hr : Γ ⊢[PRAAx] le r L)
    (large : Γ ⊢[PRAAx] le (orderBound p s₀ M L C (M*B)) N)
    (z : Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (g : Γ ⊢[PRAAx] witnesses s (pw p N) G W) (hW : Γ ⊢[PRAAx] le W s₀) :
    Γ ⊢[PRAAx] valLE (distanceSum p U m H (images p U m H s R G W) W j) (valFin (s₀*r) L) :=
  sum_le hp u dim hL hr z hj b (image_generators hp u large z g) hW

#print axioms twist_far
#print axioms witnesses_at
#print axioms images_at
#print axioms image_generators
#print axioms twist_sum

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
