import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalRawPrefixUpper

/-! A prime change of level on the literal principal Dirichlet prefix.
At every rational input and all sampling clocks it removes exactly the
positive multiples of the prime, including when the prime already divides
the modulus. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrimePrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalHorner (qmul qadd qzero qmul_canonical canonical_congr positive_product)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_add qmul_zero_left)
open GaussianDominantPairAlgebra (radius_congr)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMultiples (multipleBody multipleBit bit_at strideBody)
open GaussianRationalBlockSums (mask_kept mask_zero)
open ChangedLevelPrimePrefix (partition_of_rows coprime_right nonunit_multiple)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorCommonHead (unitSample unitTable unit_table_at subst_unitTable)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open CorrectedCharacterScheduledTail (tableData body_at subst_tableData)
open CorrectedCharacterWeightedTail (body)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (q K p a b tp tn den : PTm n) : PTm n := tableData (unitTable q) q K p a b tp tn den
ipra_subst data [subst_tableData,subst_unitTable]

def removed (L q d K p a b tp tn den : PTm n) : PTm n :=
  sum (strideBody body) L (pairT d (data q K p a b tp tn den))

theorem row_at (q K p a b tp tn den i : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] inst2 body i (data q K p a b tp tn den) ≐ unitDirichletRow q K p (succ i) a b tp tn den :=
  (body_at (unitTable q) q K p a b tp tn den i).eqTrans
    (qmul_congr (unit_table_at _ _ (Common.pos_of_one_le hq)) (.eqRefl _))

private theorem row_split (q d K p a b tp tn den i : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d) :
    let X := data q K p a b tp tn den
    let Y := data (q*d) K p a b tp tn den
    Γ ⊢[PRAAx] inst2 body i X ≐ qadd (inst2 body i Y) (inst2 (multipleBody body) i (pairT d X)) := by
  intro X Y
  let m := succ i
  have hd' := prime_eq_succ_pred hd
  have hQ := positive_product _ _ hq (Common.one_le_of_pos hd')
  have rX := row_at q K p a b tp tn den i hq
  have rY := row_at (q*d) K p a b tp tn den i hQ
  have canonical := canonical_congr rX (qmul_canonical _ _)
  refine (eq_or_ne (rem m d) zero).orE ?_ ?_
  · let Δ := (rem m d ≐ zero) :: Γ
    have e : Δ ⊢[PRAAx] inst2 multipleBit i d ≐ one := by rw [bit_at]; exact eqb_of_eq Prf.hyp0
    have on : Δ ⊢[PRAAx] neg (inst2 multipleBit i d ≐ zero) := .impI (succ_ne_zero' _ (e.wk.eqSymm.eqTrans Prf.hyp0))
    have mask : Δ ⊢[PRAAx] unitSample (q*d) m ≐ qzero :=
      radius_congr (eqb_of_ne (nonunit_multiple hd.wk Prf.hyp0)) (.eqRefl one)
    have vanishes := rY.wk.eqTrans ((qmul_congr mask (.eqRefl _)).eqTrans (qmul_zero_left _))
    exact ((qadd_congr vanishes (mask_kept multipleBit body d X i on)).eqTrans (qzero_add _ canonical.wk)).eqSymm
  · let Δ := neg (rem m d ≐ zero) :: Γ
    have off : Δ ⊢[PRAAx] inst2 multipleBit i d ≐ zero := by rw [bit_at]; exact eqb_of_ne Prf.hyp0
    have cop : Δ ⊢[PRAAx] gcd m d ≐ one := coprime_right hd.wk (Common.succ_pos i) Prf.hyp0
    have same : Δ ⊢[PRAAx] eqb (gcd m (q*d)) one ≐ eqb (gcd m q) one := by
      refine (eq_or_ne (gcd m q) one).orE ?_ ?_
      · exact (eqb_of_eq (coprime_mul (Common.succ_pos i) Prf.hyp0 cop.wk)).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
      · have nd : neg (gcd m q ≐ one) :: Δ ⊢[PRAAx] neg (gcd m (q*d) ≐ one) :=
          .impI (.impE Prf.hyp1 (cop_left (Common.pos_of_one_le hq.wk.wk.wk) Prf.hyp0))
        exact (eqb_of_ne nd).eqTrans (eqb_of_ne Prf.hyp0).eqSymm
    have eq := rY.wk.eqTrans ((qmul_congr (radius_congr same (.eqRefl one)) (.eqRefl _)).eqTrans rX.wk.eqSymm)
    exact ((qadd_congr eq (mask_zero multipleBit body d X i off)).eqTrans (qadd_zero_right _ canonical.wk)).eqSymm

theorem partition (q d L K p a b tp tn den : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx] rawHead (d*L) q K p a b tp tn den ≐
      qadd (rawHead (d*L) (q*d) K p a b tp tn den) (removed L q d K p a b tp tn den) := by
  apply partition_of_rows body d L (data q K p a b tp tn den) (data (q*d) K p a b tp tn den) (prime_eq_succ_pred hd)
  let sh (z : PTm n) := Syn.shift z
  have hds : Γ.map Fm.shift ⊢[PRAAx] prime (sh d) := by simpa [sh,Fm.shift,Syn.shift] using hd.shift
  simpa only [sh,Syn.shift,subst_data,PTm.subst_mul] using
    row_split (sh q) (sh d) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (var 0) (Order.shift_one_le hq) hds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrimePrefix
