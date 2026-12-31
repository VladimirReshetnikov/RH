import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMarkedStabilizer

/-! # A level consisting of two full row conditions

Reuse the three-slot reader with the first condition repeated. The
modulus needed for principal inclusion is still just the product of
the two primes. One can forget any third row condition. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra (subst_integralRect)
open RationalMatrixValuation (fixesRows)
open RationalNormRows (pair repeat_integer)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2}

def fullData (p q U h B : PTm n) :=
  let W := blockMetric B U h
  threeData p q p (U*h) (U*h) W W

ipra_subst fullData [subst_threeData,subst_blockMetric]

variable {p q l N U h A B J r E a H d γ t u : PTm n}

private theorem drop_repeat (hl : Γ ⊢[PRAAx] prime l) (f : Γ ⊢[PRAAx] dvd l (p*q*p)) :
    Γ ⊢[PRAAx] dvd l (p*q) := by
  ipra_cases euclid_lemma_at hl f as [dv,dp]
  · exact dv
  exact dvd_trans_all dp (dvd_of_multiple (.eqRefl (p*q)))

theorem full_level (U : PTm n) (ab : Γ ⊢[PRAAx] pair A B h (p*q)) :
    Γ ⊢[PRAAx] marksAtLevel threeMarks (U*h) (p*q) (fullData p q U h B) := by
  have iw := repeat_integer U ab.andE₂.andE₁
  have lev := three_level (p := p) (q := q) (n₀ := p) iw iw
  unfold marksAtLevel
  ipra_enter [hi,hl] with [lev] using [subst_marksAtLevel,subst_fullData,subst_threeData,
    subst_blockMetric,subst_inst2,subst_prime,subst_dvd,subst_integralRect]
  have row := mark_level_at lev hi hl
  exact .andI (drop_repeat hl row.andE₁) row.andE₂

theorem full_rows (L : PTm 2) (U h B d γ t u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) :
    let m := U*h
    let W := blockMetric B U h
    Γ ⊢[PRAAx] Fm.iff (rowMarks L threeMarks m d (fullData p q U h B) γ t u)
      (fixesRows p one W m (changeAt L p m d γ t u) m ⋏
       fixesRows q one W m (changeAt L q m d γ t u) m) := by
  intro m W
  refine (three_rows L m m W W d γ t u hp hq hp).iffTrans (.iffI ?_ ?_)
  · ipra_enter [f]
    exact .andI f.andE₁ f.andE₂.andE₁
  ipra_enter [f]
  exact .andI f.andE₁ (.andI f.andE₂ f.andE₁)

theorem forget_rows (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hn : Γ ⊢[PRAAx] prime N)
    (f : Γ ⊢[PRAAx] markedSend L threeMarks E a H U h d
      (threeData p q N (U*h) r (blockMetric B U h) J) γ t u) :
    Γ ⊢[PRAAx] markedSend L threeMarks E a H U h d (fullData p q U h B) γ t u := by
  have rows := (three_rows L _ _ _ _ d γ t u hp hq hn).iffMp f.andE₂
  exact .andI f.andE₁ ((full_rows L U h B d γ t u hp hq).iffMpr (.andI rows.andE₁ rows.andE₂.andE₁))

#print axioms subst_fullData
#print axioms full_level
#print axioms full_rows
#print axioms forget_rows

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
