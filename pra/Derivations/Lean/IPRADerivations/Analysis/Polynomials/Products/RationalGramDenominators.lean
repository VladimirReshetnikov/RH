import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralGram
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! The product of the literal coefficient denominators detects
all exceptional primes. The product only uses the original input lists. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDenominator

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open Primes (prime)
open RationalNormalForm (denominator_positive)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open RationalIntegralBuffers (coefficients)
open RationalIntegralGram (matrix row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split (p A B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] neg (dvd p (A*B))) :
    Γ ⊢[PRAAx] neg (dvd p A) ⋏ neg (dvd p B) := by
  have pos := prime_eq_succ_pred hp
  exact .andI (.impI (h.wk.impE (dvd_mul' pos.wk _ Prf.hyp0)))
    (.impI (h.wk.impE (dvd_congr (mul_comm _ _) (dvd_mul' pos.wk _ Prf.hyp0))))

theorem factor (f : PTm 2) (p x i N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] neg (dvd p (ap2 (prodF f) N x))) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] neg (dvd p (inst2 f i x)) := by
  have eq := (congrAp2 (prodF f) (eq_add_of_le hi) (.eqRefl x)).eqTrans
    (prod_split_at f (succ i) (monus N (succ i)) x)
  ipra_rw [eq,prod_succ f i x] at h using [dvd]
  exact (split _ _ _ hp (split _ _ _ hp h).andE₁).andE₂

def scalarBody : PTm 2 := denominatorOf (entry (var 1) (var 0))
def vector (C H : PTm n) := ap2 (prodF scalarBody) H C
def cellBody : PTm 2 := vector (entry (fstT (var 1)) (var 0)) (sndT (var 1))
def line (U k d : PTm n) := ap2 (prodF cellBody) k (pairT U (succ d))
def lineBody : PTm 2 := line (entry (fstT (var 1)) (var 0))
  (fstT (sndT (var 1))) (sndT (sndT (var 1)))
def table (A h k d : PTm n) := ap2 (prodF lineBody) h (pairT A (pairT k d))
def total (F m P Q h k d : PTm n) := vector F m*(table P h k d*table Q h k d)

ipra_subst vector
ipra_subst line
ipra_subst table
ipra_subst total [subst_vector,subst_table]

theorem line_entry (U d i : PTm n) :
    Γ ⊢[PRAAx] inst2 cellBody i (pairT U (succ d)) ≐ vector (entry U i) (succ d) := by
  ipra_congr (vector (entry (var 0) (var 1)) (var 2) : PTm 3)
    with [fst_pair U (succ d),.eqRefl i,snd_pair U (succ d)]
    using [inst2,cellBody,subst_vector,subst_entry]

theorem table_entry (A k d t : PTm n) :
    Γ ⊢[PRAAx] inst2 lineBody t (pairT A (pairT k d)) ≐ line (entry A t) k d := by
  have h := snd_pair (Γ := Γ) A (pairT k d)
  ipra_congr (line (entry (var 0) (var 1)) (var 2) (var 3) : PTm 4)
    with [fst_pair A (pairT k d),.eqRefl t,h.fstE,h.sndE] using [inst2,lineBody,subst_line,subst_entry]

theorem vector_positive (C H : PTm n) : Γ ⊢[PRAAx] le one (vector C H) := by
  unfold vector
  ipra_induct_upto H
  · exact le_congr (.eqRefl _) (prod_zero _ _).eqSymm (le_refl one)
  · ipra_step [ih,_hi]
    refine le_congr (.eqRefl _) (prod_succ _ _ _).eqSymm (Common.one_le_mul _ _ ih ?_)
    simp only [scalarBody,subst_denominatorOf,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact denominator_positive _

theorem line_positive (U k d : PTm n) : Γ ⊢[PRAAx] le one (line U k d) := by
  unfold line
  ipra_induct_upto k
  · exact le_congr (.eqRefl _) (prod_zero _ _).eqSymm (le_refl one)
  · ipra_step [ih,_hi]
    refine le_congr (.eqRefl _) (prod_succ _ _ _).eqSymm (Common.one_le_mul _ _ ih ?_)
    exact le_congr (.eqRefl _) (line_entry _ _ _).eqSymm (vector_positive _ _)

theorem table_positive (A h k d : PTm n) : Γ ⊢[PRAAx] le one (table A h k d) := by
  unfold table
  ipra_induct_upto h
  · exact le_congr (.eqRefl _) (prod_zero _ _).eqSymm (le_refl one)
  · ipra_step [ih,_hi]
    refine le_congr (.eqRefl _) (prod_succ _ _ _).eqSymm (Common.one_le_mul _ _ ih ?_)
    exact le_congr (.eqRefl _) (table_entry _ _ _ _).eqSymm (line_positive _ _ _)

theorem positive (F m P Q h k d : PTm n) : Γ ⊢[PRAAx] le one (total F m P Q h k d) :=
  Common.one_le_mul _ _ (vector_positive _ _)
    (Common.one_le_mul _ _ (table_positive _ _ _ _) (table_positive _ _ _ _))

theorem clean (p C H : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] neg (dvd p (vector C H))) : Γ ⊢[PRAAx] coefficients p C H := by
  unfold coefficients
  ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,dvd,subst_vector]
  have ht := factor scalarBody _ _ _ _ hp h hi
  simpa only [inst2,scalarBody,subst_denominatorOf,subst_entry,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,RationalDeterminantPrimeIntegral.integral] using ht

theorem clean_table (p A h k d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (good : Γ ⊢[PRAAx] neg (dvd p (table A h k d))) :
    Γ ⊢[PRAAx] matrix p A h k d := by
  unfold matrix
  ipra_enter [ht] with [hp,good] using [Fermat.subst_prime,dvd,subst_table]
  ipra_scope t sh Δ shifting [A,k,d]
  have atRow := factor lineBody _ _ _ _ hp good ht
  ipra_rw [table_entry A' k' d' t] at atRow using [dvd]
  unfold row
  ipra_enter [hi] with [hp,atRow] using [Fermat.subst_prime,dvd,subst_line,subst_entry]
  have atCell := factor cellBody _ _ _ _ hp atRow hi
  exact clean _ _ _ hp (.impI (atCell.wk.impE (dvd_congr (line_entry _ _ _).eqSymm Prf.hyp0)))

theorem outside (p F m P Q h k d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (good : Γ ⊢[PRAAx] neg (dvd p (total F m P Q h k d))) :
    Γ ⊢[PRAAx] coefficients p F m ⋏ matrix p P h k d ⋏ matrix p Q h k d := by
  have all := split _ _ _ hp good
  have pair := split _ _ _ hp all.andE₂
  exact .andI (clean _ _ _ hp all.andE₁) (.andI (clean_table _ _ _ _ _ hp pair.andE₁)
    (clean_table _ _ _ _ _ hp pair.andE₂))

#print axioms positive
#print axioms outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDenominator

namespace LeanProofs.IPRA.Analysis.RationalGramDenominators

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDenominator
  (split factor scalarBody vector cellBody line lineBody table total subst_vector subst_line
    subst_table subst_total line_entry table_entry vector_positive line_positive table_positive
    positive clean clean_table outside)

end LeanProofs.IPRA.Analysis.RationalGramDenominators
