import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLiteral

/-! Construct a direct packet for a whole column of a class.
Every group row reads the requested coefficient. The weight
on the first row is one and all other weights are zero. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianScalarColumnSelection (cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def literalBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  pointer (fstT a) (cell (sndT a) (fstT b + var 1) (sndT b))

def weightBody : PTm 3 := unitPointer (var 2) (var 0)

def literalPacket (L H k G p j : PTm n) :=
  pairT (table literalBody G k (pairT (pairT L H) (pairT (k*p) j))) (table weightBody G one L)

ipra_subst literalPacket [subst_table]

variable (W L H k G p j t : PTm n)

theorem read_pointer (y : PTm n) (ht : Γ ⊢[PRAAx] lt t G) (hy : Γ ⊢[PRAAx] lt y k) :
    let a := direct W (literalPacket L H k G p j) k G
    Γ ⊢[PRAAx] cell (fstT a) t y ≐ get W (pointer L (cell H (k*p+y) j)) := by
  intro a
  refine (cell_congr (fst_pair _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((matrix_at W _ G k _ _ ht hy).eqTrans ?_)
  have e : Γ ⊢[PRAAx] cell (fstT (literalPacket L H k G p j)) t y ≐ pointer L (cell H (k*p+y) j) := by
    refine (cell_congr (fst_pair _ _) (.eqRefl _) (.eqRefl _)).eqTrans
      ((table_lookup literalBody _ _ _ _ _ ht hy).eqTrans ?_)
    ipra_eval [literalBody,subst_pointer]
  ipra_rw [e] using [subst_get]

theorem read_weight (ht : Γ ⊢[PRAAx] lt t G) :
    let a := direct W (literalPacket L H k G p j) k G
    Γ ⊢[PRAAx] cell (sndT a) t zero ≐ get W (unitPointer L t) := by
  intro a
  refine (cell_congr (snd_pair _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((matrix_at W _ G one _ _ ht (le_refl one)).eqTrans ?_)
  have e : Γ ⊢[PRAAx] cell (sndT (literalPacket L H k G p j)) t zero ≐ unitPointer L t := by
    refine (cell_congr (snd_pair _ _) (.eqRefl _) (.eqRefl _)).eqTrans
      ((table_lookup weightBody _ _ _ _ _ ht (le_refl one)).eqTrans ?_)
    ipra_eval [weightBody,subst_unitPointer]
  ipra_rw [e] using [subst_get]

#print axioms read_pointer
#print axioms read_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
