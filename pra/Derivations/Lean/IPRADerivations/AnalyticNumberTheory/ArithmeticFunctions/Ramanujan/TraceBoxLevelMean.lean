import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.QuadraticFractionProjection
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxMixedColumn

/-! # Filtering a trace array at a principal square level

A single guarded mean uses D^(L φ(P)) characters. On the trace
lattice its target is the level bit computed directly from the
input, before multiplying by the different. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra
open HermitianForms (norm)
open QuadraticPrimitive (disc inverse)
open QuadraticPrincipalIdeal (norm_square)
open LeanProofs.IPRA.Analysis
open FiniteFourier (fractionMean fraction_projection)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalNaturalScale (naturalPoint)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Arithmetic hypotheses shared by the original and changed frames.
The witnesses give derivations of the Bézout and inverse identities. -/
structure LevelData (Γ : List (Fm PTm n)) (T P M l : PTm n) (π : QT n) : Prop where
  conductor : Γ ⊢[PRAAx] le one P
  positive : Γ ⊢[PRAAx] le one M
  norm_eq : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) π) (ZT.ofNat M)
  primitive : ∃ A B : ZT n, Γ ⊢[PRAAx] ZT.eq (A*π.re+B*π.im) (ZT.ofNat one)
  unramified : ∃ e h : ZT n, Γ ⊢[PRAAx] inverse (disc (-ZT.ofNat T) (ZT.ofNat one)) M e h
  coprime : Γ ⊢[PRAAx] gcd P (M*M) ≐ one
  annihilator : Γ ⊢[PRAAx] dvd P (pw T l)

theorem LevelData.wk {T P M l : PTm n} {π : QT n} {ψ : Fm PTm n}
    (data : LevelData Γ T P M l π) : LevelData (ψ :: Γ) T P M l π := by
  obtain ⟨hp,hm,hn,⟨A,B,hb⟩,⟨e,h,hd⟩,hc,ht⟩ := data
  exact ⟨hp.wk,hm.wk,hn.wk,⟨A,B,hb.wk⟩,⟨e,h,hd.wk⟩,hc.wk,ht.wk⟩

def estimate (f g : ZB) (L T P D x t z : PTm n) (η : QT n) :=
  let N := L*phi P
  distanceBounded (fractionMean (mixedRe f g) (mixedIm f g) η D P N (arrayArgs T P D x) t)
    (naturalPoint z) one (pw D N * unit t)

def meanLaw (f g : ZB) (L T P M l x t : PTm n) (π : QT n) :=
  let D := M*M
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  let z := mixedBit f g L T P D x η
  let b := levelBit f g L T P D x η
  Fm.iff (le one z) (differentLattice f g L T P l x ⋏ le one b) ⋏
    estimate f g L T P D x t z η ⋏
    (differentLattice f g L T P l x ⟶ estimate f g L T P D x t b η)

theorem level_mean (f g : ZB) (L T P M l x t : PTm n) (π : QT n)
    (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] meanLaw f g L T P M l x t π := by
  obtain ⟨hp,hm,hn,⟨A,B,hb⟩,⟨e,h,hd⟩,hc,ht⟩ := data
  have c := mixed_iff f g L T P (M*M) l x _ hp (Common.one_le_mul _ _ hm hm)
    (norm_square _ _ _ _ hn) hc ht
  have a := fraction_projection (mixedRe f g) (mixedIm f g) _ _ π M P (L*phi P)
    (arrayArgs T P (M*M) x) t _ A B e h hm hp hn hb hd (Common.eqb_le_one _ _) (.iffRefl _)
  refine .andI c (.andI a (.impI ?_))
  refine fraction_projection _ _ _ _ π M P _ _ t _ A B e h hm.wk hp.wk hn.wk hb.wk hd.wk
    (Common.eqb_le_one _ _) (Prf.iffTrans ?_ c.wk.iffSymm)
  exact .iffI (.impI (.andI Prf.hyp1 Prf.hyp0)) (.impI Prf.hyp0.andE₂)

#print axioms LevelData.wk
#print axioms level_mean

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
