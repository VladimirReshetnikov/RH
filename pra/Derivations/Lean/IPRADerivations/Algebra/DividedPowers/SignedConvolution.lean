import IPRADerivations.Algebra.DividedPowers.SignedScalarLaws
import IPRADerivations.Algebra.FiniteSeries.BinomialConvolution

/-! # Binomial convolution on signed integer pairs

Accumulate the positive and negative terms together. The summation
and the choice of signs use no information about a coefficient ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def pairStep (f g : PTm 2) : PTm 3 :=
  let m := fstT (var 2)
  let a := fstT (sndT (var 2))
  let b := sndT (sndT (var 2))
  let i := var 0
  pairPlus (var 1) (pairScale (binom m i)
    (pairTimes (inst2 f i a) (inst2 g (monus m i) b)))

def pairPartial (f g : PTm 2) (A B m j : PTm n) :=
  ap2 (rec2 (pairT zero zero) (pairStep f g)) j (pairT m (pairT A B))
ipra_subst pairPartial [subst_ap2]

def pairConvolution (f g : PTm 2) (A B m : PTm n) :=
  pairPartial f g A B m (succ m)
ipra_subst pairConvolution [subst_pairPartial]

theorem pair_partial_zero (f g : PTm 2) (A B m : PTm n) :
    Γ ⊢[PRAAx] pairPartial f g A B m zero ≐ pairT zero zero := by
  simpa only [pairPartial,subst_pairT,PTm.subst_zero] using
    rec2_zero (Γ := Γ) (pairT zero zero) (pairStep f g) (pairT m (pairT A B))

theorem pair_partial_succ (f g : PTm 2) (A B m i : PTm n) :
    Γ ⊢[PRAAx] pairPartial f g A B m (succ i) ≐
      pairPlus (pairPartial f g A B m i) (pairScale (binom m i)
        (pairTimes (inst2 f i A) (inst2 g (monus m i) B))) := by
  refine (rec2_succ (pairT zero zero) (pairStep f g) i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 (pairStep f g) i (pairPartial f g A B m i) (pairT m (pairT A B)) ≐ _
  ipra_eval [pairStep,subst_pairPlus,subst_pairScale,subst_pairTimes,subst_inst2,
    binom,bden,Analysis.Products.fact]
  have e := snd_pair (Γ := Γ) m (pairT A B)
  ipra_rw [congrInst2 f (.eqRefl i) e.fstE,congrInst2 g (congrMonus (fst_pair m (pairT A B))
    (.eqRefl i)) e.sndE] using [subst_pairPlus,subst_pairScale,subst_pairTimes]

#print axioms pair_partial_zero
#print axioms pair_partial_succ

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
