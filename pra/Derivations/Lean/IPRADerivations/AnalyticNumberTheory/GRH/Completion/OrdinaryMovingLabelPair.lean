import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicExactLabel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointRelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingPointTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPointQuotient

/-! # Labels for a prefix of the ordinary point family

Use the same support and the same frames in the principal cover
and in the exact quotient. Only the labels depend on the prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicFrame (familyMask exactLabel exactLabel_at)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTwistParameter (coefficient)
open PrimeRemainderAdmissibleConductor (conductor)
open RationalDoubleCoset (TransportLevel containsPrincipal familyEquivalent isometricRows
  shortRows paddedRows)
open TerminalLiftKernel.Program (traceRadius classes)
open TerminalLiftLevel (point_quotient)

def labelBounds (F : TransportLevel) (d X U K c : PTm 1) :=
  rem d (num 18480) ≐ num 9239 ⋏ le (num 62501) X ⋏ le d X ⋏
  le one (conductor (num 18480) X) ⋏ le (fullCount (num 18480) X) (pw X (num 12)) ⋏
  le one U ⋏ le U (pw X (num 7)) ⋏ (le one K ⋏ le K (pw two (pw X (num 3)))) ⋏
  containsPrincipal F (U*(two*fullCount (num 18480) X)) K c

def movingLabel (F : TransportLevel) (L V mask : PTm 2) (N d X U K c z : PTm 1) :=
  let P := conductor (num 18480) X
  let T := atLevel d X
  let D := movingCutoff L V N d X U z
  let f := fullCount (num 18480) X
  let w := f*f*(two+two*coefficient d)
  exactLabel F (shortRows L V) (paddedRows L V) (familyMask mask)
    N T.E T.a T.C P U D (traceRadius P d U) K c w (movingArgs d X U z)

variable {Γ : List (Fm PTm 1)} {F : TransportLevel} {L V mask : PTm 2}
variable {N d X U K c z i j : PTm 1}

theorem moving_label_pair (bounds : Γ ⊢[PRAAx] labelBounds F d X U K c)
    (valid : Γ ⊢[PRAAx] isometricRows L V mask N (atLevel d X).E (atLevel d X).a
      (atLevel d X).C U (two*fullCount (num 18480) X) z)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ai : Γ ⊢[PRAAx] neg (inst2 mask i z ≐ zero))
    (aj : Γ ⊢[PRAAx] neg (inst2 mask j z ≐ zero)) :
    let idx := movingLabel F L V mask N d X U K c z
    let T := atLevel d X
    Γ ⊢[PRAAx] lt (inst2 idx i (var 0)) (classes X) ⋏
      Fm.iff (inst2 idx i (var 0) ≐ inst2 idx j (var 0))
        (familyEquivalent F L V N T.E T.a T.C U (two*fullCount (num 18480) X) T.scale c i j z) := by
  unfold labelBounds at bounds
  ipra_rcases bounds as ⟨res,hx,hd,hp,hf,pos,hu,bits,inc⟩
  let D := movingCutoff L V N d X U z
  have cover := fun r => principal_cover (shortRows L V) (paddedRows L V) (familyMask mask)
    N d X U D K (movingArgs d X U z) r res hx hd hp hf hu bits
  have q := point_quotient zero res inc (cover i) (cover j)
  have t := q.andE₂.andE₂.impE (moving_table d X res pos valid)
  have s := (t.impE hi).impE (Order.ne_zero_congr (moving_mask mask d X U D z i).eqSymm ai)
  have p := (s.impE hj).impE (Order.ne_zero_congr (moving_mask mask d X U D z j).eqSymm aj)
  dsimp only [movingLabel]
  rw [exactLabel_at,exactLabel_at]
  exact .andI (lt_of_lt_of_le p.andE₁ q.andE₁) p.andE₂.andE₂

#print axioms moving_label_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
