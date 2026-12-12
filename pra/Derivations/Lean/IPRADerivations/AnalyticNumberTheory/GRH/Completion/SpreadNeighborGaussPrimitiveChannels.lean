import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussPrimitiveRank

/-! Select exactly the primitive frequencies. A determinant
test per conductor above two suffices for every selected word,
including composite moduli with no invertible digit. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open Rank (width subst_width)
open Rank.Cofactor (disc subst_disc responses subst_responses span)
open Rank.Cofactor.Stack.BezoutWord (content subst_content primitive subst_primitive ready subst_ready
  prepared subst_prepared)
open SpreadNeighborIntegral (integral subst_integral)
variable {n : ℕ} {Γ : List (Fm PTm n)}


def primitiveData (B : Data) : Data :=
  {B with E := eqb (content (system B).q (system B).r (system B).f) one}

def rightProbes (B : Data) (C : PTm 3) :=
  Rank.Cofactor.Stack.BezoutWord.probes (system B) C (span (system B))

def invertible (B : Data) (C : PTm 3) (q y : PTm n) :=
  coprime (disc (commonMatrix B C y) (inst1 B.D y) q) q

ipra_subst invertible [subst_coprime,subst_disc,subst_commonMatrix]

theorem word_at (B : Data) (b q y : PTm n) :
    Γ ⊢[PRAAx] inst1 (system B).r (atChannel b q y) ≐ b := by
  simp only [system,inst1,atChannel,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact fst_pair _ _

theorem primitive_at (B : Data) (b q y : PTm n) :
    Γ ⊢[PRAAx] inst1 (primitiveData B).E (atChannel b q y) ≐ eqb (content q b (inst1 B.F y)) one := by
  change Γ ⊢[PRAAx] Syn.subst ![atChannel b q y] (primitiveData B).E ≐ _
  simp only [primitiveData,subst_eqb,subst_content,PTm.subst_succ,PTm.subst_zero]
  change Γ ⊢[PRAAx] eqb (content (inst1 (system B).q (atChannel b q y))
    (inst1 (system B).r (atChannel b q y)) (inst1 (lift B.F) (atChannel b q y))) one ≐ _
  ipra_rw [modulus,word_at,lifted] using [subst_content]

theorem prepare_word (B : Data) (C : PTm 3) (q b y : PTm n)
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (integers : Γ ⊢[PRAAx] integral (commonMatrix B C y) (inst1 B.D y))
    (unit : Γ ⊢[PRAAx] invertible B C q y)
    (hit : Γ ⊢[PRAAx] inst1 (primitiveData B).E (atChannel b q y) ≐ one) :
    Γ ⊢[PRAAx] prepared (system B) C (inst1 (span (system B)) (atChannel b q y)) (atChannel b q y) := by
  have p := Common.eq_of_eqb ((primitive_at B b q y).eqSymm.eqTrans hit)
  have z : Γ ⊢[PRAAx] inst1 (system B).z (atChannel b q y) ≐ y := by
    simp only [system,inst1,atChannel,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
    ipra_rw* [snd_pair]
  change Γ ⊢[PRAAx] ready B.T C (inst1 (system B).q (atChannel b q y)) (inst1 (lift B.D) (atChannel b q y))
    (inst1 (span (system B)) (atChannel b q y)) (inst1 (lift B.F) (atChannel b q y))
    (inst1 (system B).z (atChannel b q y)) (inst1 (system B).r (atChannel b q y))
  ipra_rw [modulus,lifted,first_columns,lifted,z,word_at] using [subst_ready]
  exact .andI p (.andI room (.andI integers unit))

theorem row_of_primitive (B : Data) (C : PTm 3) (q y : PTm n)
    (hq : Γ ⊢[PRAAx] lt two q)
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (integers : Γ ⊢[PRAAx] integral (commonMatrix B C y) (inst1 B.D y))
    (unit : Γ ⊢[PRAAx] invertible B C q y) :
    Γ ⊢[PRAAx] eligible (primitiveData B) (rightProbes B C) q y := by
  unfold eligible
  ipra_enter [_hb,hit] with [hq,room,integers,unit] using [subst_inst1,subst_width,subst_probeWidth,
    subst_commonMatrix,subst_integral,subst_atChannel,subst_responses,subst_invertible]
  have g := prepare_word B C _ _ _ room integers unit hit
  have p := le_congr (.eqRefl _) (modulus B (var 0) (Syn.shift q) (Syn.shift y)).eqSymm (le_of_lt hq)
  have t := Rank.Cofactor.Stack.BezoutWord.implemented (system B) C (span (system B)) _ p g
  ipra_rw [first_columns] at t using [subst_responses]
  exact t

#print axioms row_of_primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
