import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMovePrefix

/-! The nonempty suffix fold starts from the first retained column, preserving the original list order. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)
open LiftSubst (count subst_count product subst_product product_count product_term product_exponent
  product_vector term subst_term vector subst_vector exponent subst_exponent)
open LiftSubst (expansion subst_expansion expansion_succ linear subst_linear power subst_power power_succ
  params subst_params)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnPower (p F S H M d U A j : PTm n) :=
  power p F S H (linear M d U j) (entry A j)
ipra_subst columnPower [subst_power,subst_entry,subst_linear]

def suffixData (p F S H M d U A s : PTm n) :=
  params p F S H M (pairT (pairT d U) (pairT A s))
ipra_subst suffixData [subst_params]

def firstColumn : PTm 1 :=
  let u := fstT (var 0)
  let v := sndT (var 0)
  let w := sndT v
  columnPower (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT v) (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (sndT (sndT w))

def nextColumn : PTm 3 :=
  let u := fstT (var 2)
  let v := sndT (var 2)
  let w := sndT v
  let P := columnPower (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT v) (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (sndT (sndT w) + succ (var 0))
  product (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u)) (var 1) P

/-- The nonempty product of the columns from s through s + k inclusive. -/
def suffix (p F S H M d U A s k : PTm n) :=
  ap2 (rec2 firstColumn nextColumn) k (suffixData p F S H M d U A s)
ipra_subst suffix [subst_suffixData]

theorem suffix_zero (p F S H M d U A s : PTm n) :
    Γ ⊢[PRAAx] suffix p F S H M d U A s zero ≐ columnPower p F S H M d U A s := by
  refine (rec2_zero firstColumn nextColumn _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 firstColumn (suffixData p F S H M d U A s) ≐ _
  ipra_eval [inst1,firstColumn,suffixData,params,subst_columnPower]

theorem suffix_succ (p F S H M d U A s k : PTm n) :
    Γ ⊢[PRAAx] suffix p F S H M d U A s (succ k) ≐
      product p F S H (suffix p F S H M d U A s k) (columnPower p F S H M d U A (s + succ k)) := by
  refine (rec2_succ firstColumn nextColumn k _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 nextColumn k (suffix p F S H M d U A s k) (suffixData p F S H M d U A s) ≐ _
  ipra_eval [nextColumn,suffixData,params,subst_product,subst_columnPower]

theorem split_expansion (p F S H M d U A s k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] expansion p F S H M d U A (s + succ k) ≐
      product p F S H (expansion p F S H M d U A s) (suffix p F S H M d U A s k) := by
  ipra_induct k using [subst_expansion,subst_suffix,subst_product]
  · ipra_rw [add_succ,add_zero,suffix_zero] using [subst_expansion,subst_product]
    exact expansion_succ p F S H M d U A s
  · ipra_step [ih] with [hp,hF] using [subst_prime,subst_expansion,subst_suffix,subst_product]
    ipra_scope j sh Δ shifting [p,F,S,H,M,d,U,A,s]
    ipra_rw [add_succ s' (succ j),expansion_succ p' F' S' H' M' d' U' A' (s' + succ j),ih,
      suffix_succ] using [subst_expansion,subst_product]
    exact associate p' F' S' H' _ _ _ hp hF

#print axioms suffix_zero
#print axioms suffix_succ
#print axioms split_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
