import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedReference
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadGaussianScale

/-! Pack every raw translate into a single list of scalar codes.
The order is translate, column, row, with the row varying fastest.
All history steps can reuse the product of this list's denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedArray

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (represents represents_congr)
open GaussianRootAlgebra (equal_refl)
open GaussianRationalFiberVandermonde (table_lookup)
open GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence entry)
open LeanProofs.IPRA.Analysis.SpreadGaussianScale (numerator denominator subst_numerator subst_denominator positive value)
open SpreadTranslatedTable (translate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem paired {a b i j : PTm n} (hi : Γ ⊢[PRAAx] lt i a) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] lt (i*b+j) (a*b) := by
  refine le_trans ?_ (mul_le_mul_right b hi)
  refine le_congr ?_ ?_ (add_le_add_left (i*b) hj) <;> ipra_ring

def lookup (T : PTm 3) (L d y u : PTm n) :=
  let k := quo u L
  inst3 T (rem u L) (rem k d) (pairT (quo k d) y)

ipra_subst lookup

private def body (T : PTm 3) : PTm 2 :=
  lookup T (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def flat (T : PTm 3) (G L d y : PTm n) :=
  sequence (body T) ((G*d)*L) (pairT L (pairT d y))

def cost (T : PTm 3) (G L d y : PTm n) :=
  denominator ((G*d)*L) (flat T G L d y)

def scaled (T : PTm 3) (G L d y i k : PTm n) :=
  numerator ((G*d)*L) (flat T G L d y) (k*L+i)

ipra_subst flat
ipra_subst cost
ipra_subst scaled

theorem funded (T : PTm 3) (G L d y : PTm n) :
    Γ ⊢[PRAAx] le one (cost T G L d y) := positive _ _

theorem flat_at (T : PTm 3) (G L d y u : PTm n) (hu : Γ ⊢[PRAAx] lt u ((G*d)*L)) :
    Γ ⊢[PRAAx] entry (flat T G L d y) u ≐ lookup T L d y u := by
  refine (sequence_decode (body T) hu).eqTrans ?_
  ipra_eval [body,subst_lookup]

theorem read (T : PTm 3) (G L d y g i j : PTm n) (hg : Γ ⊢[PRAAx] lt g G)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] represents (cell (translate T L d g y) i j)
      (scaled T G L d y i (g*d+j)) (cost T G L d y) := by
  have hu := paired (paired hg hj) hi
  have row := BlockSum.qr_block (i := g*d+j) (Common.pos_of_one_le
    (le_trans (Common.one_le_succ _) hi)) hi
  have col := BlockSum.qr_block (i := g) (Common.pos_of_one_le
    (le_trans (Common.one_le_succ _) hj)) hj
  have e := (flat_at T _ _ _ y _ hu).eqTrans
    (congrInst3 T row.andE₂ ((congrAp2 remF row.andE₁ (.eqRefl d)).eqTrans col.andE₂)
      (congrPairT ((congrAp2 quoF row.andE₁ (.eqRefl d)).eqTrans col.andE₁) (.eqRefl y)))
  exact represents_congr (e.eqTrans (table_lookup T L d (pairT g y) i j hi hj).eqSymm)
    (equal_refl _) (.eqRefl _) (value _ _ _ hu)

#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedArray
