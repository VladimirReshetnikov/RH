import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedSource

/-! Use raw degree-m coefficient lists for a local determinant and
its quotient. Compute the multiplier in the signed test directly
from the quotient program at the current prime. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedProgram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicScalarNorm (norm subst_norm)
open RationalMonicSplitProduct (productRemainder)
open RationalPrimeValuation (ratio)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCrossScalar (rows subst_rows shaped ready)
open TerminalLocalBasis (field)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalConstant (constant)
open TerminalLocalPair (element)
open TerminalLocalPrime (rational)
open TerminalWeightedSource (Programs columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotient (F m : PTm 1) (U : PTm 2) : PTm 2 :=
  let j := scalarAt m (var 1)
  norm (rows (scalarAt F (var 1)) j) (rows U j) j

def programs (z : Programs) (F m : PTm 1) (U : PTm 2) := { z with quotient := quotient F m U }

theorem read (F m : PTm 1) (U : PTm 2) (p x : PTm n) :
    inst2 (quotient F m U) p x =
      norm (rows (scalarAt F x) (scalarAt m x)) (rows (inst2 U p x) (scalarAt m x)) (scalarAt m x) := by
  simp only [quotient,inst2,subst_norm,subst_rows,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

def identities (p F m X Y D U : PTm n) (v : ZT n) :=
  let f := rows F m
  let b := rows U m
  coefficients p U m ⋏
    ((Y ≐ productRemainder f (rows D m) X m ⋏
      productRemainder f (rows D m) b m ≐ constant (ratio p v.pos v.neg) m) ⋎
     (productRemainder f (constant (ratio p v.pos v.neg) m) X m ≐ productRemainder f Y b m))

theorem change (p r F m P Q L R h k d S D U : PTm n) (u v e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (a : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (ratio p u.pos u.neg) r F m L R h k d)
    (b : Γ ⊢[PRAAx] identities p F m (element F m P Q h k d) (element F m L R h k d) D U v)
    (cost : Γ ⊢[PRAAx] zle (ZT.ofNat S*(ZT.ofNat (r+r)*u+v)) e) :
    Γ ⊢[PRAAx] TerminalWeightedChange.test p r F m L R h k d S (rational F m P Q h k d)
      (norm (rows F m) (rows U m) m) u v e := by
  refine .andI a (.andI ?_ cost)
  have f := field _ _ _ a.andE₁
  have t := field _ _ _ b.andE₁
  have x := (ready F m (TerminalCrossGram.gram P Q d h k) k (d+d) hm).andE₂.andE₂
  have y := (ready F m (TerminalCrossGram.gram L R d h k) k (d+d) hm).andE₂.andE₂
  ipra_cases b.andE₂ as [index,scaled] with [hp,hm,f,t,x,y]
  · exact TerminalWeightedIndex.of_divisor _ _ _ _ _ (rows D m) _ _ hp hm
      (sequence_length _ _ _) (shaped _ _) x f (.andI (shaped _ _) (.andI (shaped _ _) (.andI t index)))
  · exact TerminalWeightedIndex.of_identity _ _ _ _ _ _ _ hp hm
      (sequence_length _ _ _) (shaped _ _) x y (shaped _ _) f t scaled

theorem changed_columns (z : Programs) (F m : PTm 1) (U : PTm 2)
    (p r P Q h k d S D x : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt m x))
    (a : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (ratio p (z.shift.val p x).pos (z.shift.val p x).neg)
      r (scalarAt F x) (scalarAt m x) (inst2 z.left p x) (inst2 z.right p x) h k d)
    (b : Γ ⊢[PRAAx] identities p (scalarAt F x) (scalarAt m x)
      (element (scalarAt F x) (scalarAt m x) P Q h k d)
      (element (scalarAt F x) (scalarAt m x) (inst2 z.left p x) (inst2 z.right p x) h k d)
      D (inst2 U p x) (z.index.val p x))
    (cost : Γ ⊢[PRAAx] zle (ZT.ofNat S*(ZT.ofNat (r+r)*z.shift.val p x+z.index.val p x)) e) :
    Γ ⊢[PRAAx] columns (programs z F m U) p r (scalarAt F x) (scalarAt m x) P Q h k d S x e := by
  refine .orI₂ ?_
  simp only [programs,read]
  exact change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm a b cost

#print axioms changed_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedProgram
