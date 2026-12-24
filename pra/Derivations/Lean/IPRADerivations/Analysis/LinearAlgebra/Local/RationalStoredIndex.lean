import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBoundedInputs

/-! # Recovering a bounded norm factor from a stored column

Pack the index t with the residues of the column modulo t² in radix C².
For t ≥ 2 the rounded norm passes the test. When t = 1 even a rejected
column decodes to index one. Both cases use the same storage term. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good subst_choose choose_good choose_of_one)
open LeanProofs.IPRA.Foundations.PositiveRadixPair
  (index_pack word_pack pack subst_pack pack_lt)
open RationalDigitColumns (column subst_column)
open RationalIntegralBlocks (integerRect integerBasis)
open RationalIntegralRepresentation (norm subst_norm rounded)
open RationalResidueColumn (code subst_code code_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E m C X t : PTm n}

def store (m C t X : PTm n) := pack C t (code X m (t*t) (C*C))

ipra_subst store [subst_pack,subst_code]

theorem store_lt (m X : PTm n) (ht : Γ ⊢[PRAAx] le one t) (cap : Γ ⊢[PRAAx] le t C) :
    Γ ⊢[PRAAx] lt (store m C t X) (size m C) := by
  have hc := le_trans ht cap
  exact pack_lt ht cap (code_lt X m (t*t) (Common.one_le_mul C C hc hc))

theorem read_store (m X : PTm n) (ht : Γ ⊢[PRAAx] le one t) (cap : Γ ⊢[PRAAx] le t C) :
    Γ ⊢[PRAAx] input m C (store m C t X) ≐ column m (C*C) (code X m (t*t) (C*C)) := by
  unfold input store
  ipra_rw [word_pack (code X m (t*t) (C*C)) ht cap] using [subst_column]

theorem accept_store (base : Γ ⊢[PRAAx] integerBasis E m)
    (ix : Γ ⊢[PRAAx] integerRect X m one) (hm : Γ ⊢[PRAAx] le one m)
    (cap : Γ ⊢[PRAAx] le t C) (g : Γ ⊢[PRAAx] good t (norm E m X)) :
    Γ ⊢[PRAAx] accepted E m C (store m C t X) ≐ t := by
  unfold accepted
  have read := index_pack (code X m (t*t) (C*C)) g.andE₁ cap
  ipra_rw [read_store m X g.andE₁ cap] using [subst_choose,subst_norm]
  unfold store
  ipra_rw [read] using [subst_choose]
  ipra_rcases lt_or_le one t as large | small with [base,ix,hm,cap,g]
  · exact choose_good (rounded base ix hm large cap g).andE₂
  have e := le_antisymm small g.andE₁
  exact (choose_of_one _ e).eqTrans e.eqSymm

#print axioms store_lt
#print axioms read_store
#print axioms accept_store

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
