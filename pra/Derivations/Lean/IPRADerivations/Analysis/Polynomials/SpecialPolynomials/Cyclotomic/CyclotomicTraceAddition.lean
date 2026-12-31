import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPowerMatrix
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapAdd
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ReductionDiscriminant

/-! # Recovering a sum of cyclotomic powers from its traces

The first φ(P) shifted Ramanujan traces form a nonsingular matrix on
the power basis. Apply its computed left inverse to an addition law
on three trace columns to obtain the same law for every coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GRH.SpreadNeighborTraceReduction (core core_shape core_rank reduction at_slot in_period
  front subst_front front_at period_trace)
open GRH.TerminalVacuumCyclotomicHornerTrace (arithmetic_signed)
open GRH.SpreadOrthogonalProjector (dual dual_identity)
open Totient (phi)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qadd)
open GaussianRationalRightMapRank (rightMap right_map_column_add)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianSignedAction (code)
open GaussianSignedScalar (signed_add signed_balance signed_canonical signed_congr)
open GaussianTranslatedNonconstant (recode_congr recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P i j k l : PTm n}

theorem trace_entry (hp : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hj : Γ ⊢[PRAAx] lt j P) :
    Γ ⊢[PRAAx] cell (front P) i j ≐ code (Ramanujan.signed P (j+monus P i)) :=
  (front_at hp hi hj).eqTrans ((period_trace j hp (le_of_lt (in_period hp hi))).eqSymm.eqTrans
    (arithmetic_signed _ _))

theorem recover (hp : Γ ⊢[PRAAx] le two P) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hj : Γ ⊢[PRAAx] lt j P) :
    let m := phi P
    Γ ⊢[PRAAx] cell (rightMap (dual (core P) m m) (front P) m m P) i j ≐
      code (coefficient P i j) := by
  intro m
  have h := dual_identity (core P) m m (core_shape P) (core_rank hp)
  have e := (at_slot hi hj).eqTrans (coefficient_code P i j (le_trans Common.one_le_two hp) hi)
  exact (left_inverse_map_at _ _ (reduction P) _ _ _ _ _ h hi hj).eqTrans
    ((recode_congr e).eqTrans (recode_eq _ (signed_canonical _ _)))

def traceSum (P j k l : PTm n) :=
  Fm.all (ZT.eq (Ramanujan.signed (Syn.shift P) (Syn.shift j+var 0) +
    Ramanujan.signed (Syn.shift P) (Syn.shift k+var 0))
    (Ramanujan.signed (Syn.shift P) (Syn.shift l+var 0)))

ipra_subst traceSum [ZT.subst_eq,ZT.subst_add,Ramanujan.subst_signed]

theorem trace_sum_at (t : PTm n) (h : Γ ⊢[PRAAx] traceSum P j k l) :
    Γ ⊢[PRAAx] ZT.eq (Ramanujan.signed P (j+t) + Ramanujan.signed P (k+t))
      (Ramanujan.signed P (l+t)) := by
  ipra_elim h at t using [traceSum,ZT.subst_eq,ZT.subst_add,Ramanujan.subst_signed]

theorem coefficient_add (hp : Γ ⊢[PRAAx] le two P) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hj : Γ ⊢[PRAAx] lt j P) (hk : Γ ⊢[PRAAx] lt k P) (hl : Γ ⊢[PRAAx] lt l P)
    (h : Γ ⊢[PRAAx] traceSum P j k l) :
    Γ ⊢[PRAAx] ZT.eq (coefficient P i j + coefficient P i k) (coefficient P i l) := by
  let m := phi P
  have e := (qadd_congr (recover hp hi hj).eqSymm (recover hp hi hk).eqSymm).eqTrans
    ((right_map_column_add (dual (core P) m m) (front P) m m P i j k l hi hj hk hl (by
      ipra_enter [hr] with [hj,hk,hl,h,hp] using [m,phi,subst_front,subst_traceSum,two]
      ipra_scope r sh Δ
      have hp' := le_trans Common.one_le_two hp
      have d := trace_sum_at (monus (sh P) r) h
      exact (qadd_congr (trace_entry hp' hr hj) (trace_entry hp' hr hk)).eqTrans
        ((signed_add _ _ _ _).eqTrans ((signed_congr d).eqTrans (trace_entry hp' hr hl).eqSymm))
      )).eqTrans (recover hp hi hl))
  exact signed_balance ((signed_add _ _ _ _).eqSymm.eqTrans e)

#print axioms trace_entry
#print axioms recover
#print axioms trace_sum_at
#print axioms coefficient_add

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix
