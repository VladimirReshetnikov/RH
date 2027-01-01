import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisChoice
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.SequenceTailResidues

/-! # Reading a pivot in a dictionary of equal-sized blocks

For a secondary block of c classes with s generators each, record the
class and generator of each pivot in separate lists of length v. Only
the suffix starting at the rank of the primary block needs bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.IntervalBranch (of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length tailResidues tailResidues_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)} (A B v m s c : PTm n)

private def pivotBody : PTm 2 :=
  let data := sndT (var 1)
  let rows := fstT (sndT data)
  secondary (fstT (fstT data)) (sndT (fstT data)) (fstT rows) (sndT rows)
    (sndT (sndT data)) (var 0)

def secondaryClasses :=
  sequence (quo pivotBody (fstT (var 1))) v (pairT s (pairT (pairT A B) (pairT (pairT v m) (s*c))))

def secondaryGenerators :=
  sequence (rem pivotBody (fstT (var 1))) v (pairT s (pairT (pairT A B) (pairT (pairT v m) (s*c))))

ipra_subst secondaryClasses [subst_sequence,subst_pairT,PTm.subst_mul]
ipra_subst secondaryGenerators [subst_sequence,subst_pairT,PTm.subst_mul]

theorem secondaryClasses_length : Γ ⊢[PRAAx] length (secondaryClasses A B v m s c) ≐ v :=
  sequence_length _ _ _

theorem secondaryGenerators_length : Γ ⊢[PRAAx] length (secondaryGenerators A B v m s c) ≐ v :=
  sequence_length _ _ _

theorem secondaryClasses_at (j : PTm n) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] entry (secondaryClasses A B v m s c) j ≐ quo (secondary A B v m (s*c) j) s := by
  ipra_seq hj [pivotBody,subst_secondary,quo,subst_ap2]

theorem secondaryGenerators_at (j : PTm n) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] entry (secondaryGenerators A B v m s c) j ≐ rem (secondary A B v m (s*c) j) s := by
  ipra_seq hj [pivotBody,subst_secondary,rem,subst_ap2]

theorem secondary_decode (j : PTm n)
    (h : Γ ⊢[PRAAx] rank (transpose B v (s*c)) (s*c) v ≐ v)
    (lo : Γ ⊢[PRAAx] le (rank A v m) j) (hj : Γ ⊢[PRAAx] lt j v) :
    let a := entry (secondaryClasses A B v m s c) j
    let p := entry (secondaryGenerators A B v m s c) j
    Γ ⊢[PRAAx] lt a c ⋏ lt p s ⋏ secondary A B v m (s*c) j ≐ s*a+p := by
  intro a p
  have pos := (secondary_column A B v m (s*c) j h lo hj).andE₂
  have hs := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) pos))
  have d := div_mod_at (x := secondary A B v m (s*c) j) hs
  have ha := (secondaryClasses_at A B v m s c j hj).eqSymm
  have hp := (secondaryGenerators_at A B v m s c j hj).eqSymm
  exact .andI (lt_congr ha (.eqRefl _) (Division.quo_lt_of_lt_mul hs pos))
    (.andI (lt_congr hp (.eqRefl _) d.andE₂) (d.andE₁.eqTrans (congrAdd (congrMul (.eqRefl s) ha) hp)))

theorem secondary_pick_at (j : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hj : Γ ⊢[PRAAx] lt j v) :
    let P := secondaryGenerators A B v m s c
    Γ ⊢[PRAAx] entry (tailResidues P zero v s) j ≐ entry P j := by
  intro P
  have hp := secondaryGenerators_at A B v m s c j hj
  refine ((tailResidues_at P zero v s j hj).eqTrans (of_le _ _ (zero_le j))).eqTrans ?_
  exact (congrAp2 remF hp (.eqRefl s)).eqTrans
    ((Division.rem_idempotent (x := secondary A B v m (s*c) j) (Common.pos_of_one_le hs)).eqTrans hp.eqSymm)

theorem secondary_frame_at (i j : PTm n)
    (h : Γ ⊢[PRAAx] rank (transpose B v (s*c)) (s*c) v ≐ v)
    (hi : Γ ⊢[PRAAx] lt i v) (lo : Γ ⊢[PRAAx] le (rank A v m) j) (hj : Γ ⊢[PRAAx] lt j v) :
    let a := entry (secondaryClasses A B v m s c) j
    let p := entry (secondaryGenerators A B v m s c) j
    Γ ⊢[PRAAx] cell (frame A B v m (s*c)) i j ≐ cell B i (s*a+p) := by
  intro a p
  have e := (secondary_decode A B v m s c j h lo hj).andE₂.andE₂
  refine (secondary_at A B v m (s*c) i j h hi lo hj).eqTrans ?_
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl B, .eqRefl i, e]

#print axioms subst_secondaryClasses
#print axioms subst_secondaryGenerators
#print axioms secondaryClasses_length
#print axioms secondaryGenerators_length
#print axioms secondaryClasses_at
#print axioms secondaryGenerators_at
#print axioms secondary_decode
#print axioms secondary_pick_at
#print axioms secondary_frame_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
