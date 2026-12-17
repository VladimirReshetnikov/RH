import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde
import IPRADerivations.Foundations.MixedRadix
import IPRADerivations.Foundations.SequenceSegments
import IPRADerivations.Core.EvalTactics

/-! # Row-major storage and an address table for a rectangular array

A three-argument row, column and data program can be stored in h*k
consecutive list slots. Its address table depends only on the offset
and the shape, so it can be reused across different data programs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.TableAddress

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.MixedRadix (pos_of_lt)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr stores stored_at stored_lt)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h k i j L o x : PTm n}

def addressBody : PTm 3 := fstT (var 2) + (var 0 * sndT (var 2) + var 1)

def addresses (o h k : PTm n) := table addressBody h k (pairT o k)

private def body (f : PTm 3) : PTm 2 :=
  let k := fstT (var 1)
  Syn.subst ![quo (var 0) k,rem (var 0) k,sndT (var 1)] f

def packed (f : PTm 3) (h k x : PTm n) := sequence (body f) (h*k) (pairT k x)

ipra_subst addresses
ipra_subst packed

theorem address_at (o : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (addresses o h k) i j ≐ o + (i*k+j) := by
  refine (table_lookup addressBody h k (pairT o k) i j hi hj).eqTrans ?_
  ipra_eval [addressBody]

theorem packed_length (f : PTm 3) (h k x : PTm n) :
    Γ ⊢[PRAAx] length (packed f h k x) ≐ h*k := sequence_length _ _ _

theorem packed_at (f : PTm 3) (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry (packed f h k x) (i*k+j) ≐ Syn.subst ![i,j,x] f := by
  have qr := div_mod_unique_at (pos_of_lt hj) (congrAdd (mul_comm i k) (.eqRefl _)) hj
  refine (sequence_decode (body f) (x := pairT k x) (Order.mul_add_lt_mul hi hj)).eqTrans ?_
  simp only [inst2,body,Syn.subst_subst]
  apply Prf.eqCongr (Ax := PRAAx) f
  intro t
  fin_cases t <;> simp [quo,rem,subst_ap2,subst_fstT,subst_sndT,Syn.subst_var]
  · exact (congrAp2 _ (.eqRefl _) (fst_pair k x)).eqTrans qr.andE₁
  · exact (congrAp2 _ (.eqRefl _) (fst_pair k x)).eqTrans qr.andE₂
  · exact snd_pair k x

theorem stored_cell {f : PTm 3} (s : Γ ⊢[PRAAx] stores L o (packed f h k x))
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    let a := cell (addresses o h k) i j
    Γ ⊢[PRAAx] lt a (length L) ⋏ entry L a ≐ Syn.subst ![i,j,x] f := by
  have pos := lt_congr (.eqRefl _) (packed_length f h k x).eqSymm (Order.mul_add_lt_mul hi hj)
  have e := address_at o hi hj
  exact .andI (lt_congr e.eqSymm (.eqRefl _) (stored_lt s pos))
    ((entry_congr (.eqRefl _) e).eqTrans ((stored_at s pos).eqTrans (packed_at f x hi hj)))

#print axioms stored_cell

end LeanProofs.IPRA.Analysis.TableAddress
