import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelComposition
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelRawProduct
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedPrimitivePacket
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistValidity
import IPRADerivations.Core.BinderTactics

/-! Inducing a retained character commutes with the actual quadratic-twist
ordinal. The selected inducing packet therefore uses the original
changed-level Euler quotient at the twisted modulus. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistChangedLevel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_dvd_left dvd_mul' dvd_self' dvd_of_eq' eq_of_dvd')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelComposition (changed_raw_trans)
open ChangedLevelExponentPacket (liftRaw changedRaw changedIndex subst_liftRaw)
open ChangedLevelExponentPacketValidity
  (changedRaw_identity changedRaw_support changedRaw_product changedIndex_live subst_changedRaw)
open ChangedLevelRawProduct (liftCode lift_code_product subst_liftCode)
open GeneratedExponentTables (block block_entry count indexOfRaw rawAt)
open PrimeRemainderLegendrePacket (legendreRaw)
open PrimeRemainderLegendreValidity (legendre_index_live)
open PrimeRemainderTwistOrdinal (table table_entry twistIndex twistRaw)
open PrimeRemainderTwistValidity (twist_table_live)
open RawExponentTableProgram (rawTable totientT)
open RetainedCharacterAugmentedTable (augmentedRaw augmented_retained)
open RetainedCharacterRawProduct (laws rawProduct subst_laws subst_rawProduct)
open RetainedPrimitivePacket (conductor primitiveOrdinal induces selected_induces)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem code_congr (q Q : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] liftCode q Q A ≐ liftCode q Q B := by
  ipra_congr (liftCode (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl q, .eqRefl Q, h] using [subst_liftCode]

private theorem lift_block (q Q i A : PTm n)
    (read : Γ ⊢[PRAAx] entry (block q) i ≐ pairT (totientT q) (rawTable A q (totientT q))) :
    Γ ⊢[PRAAx] liftCode q Q A ≐ changedRaw q Q i := by
  let C := sndT (entry (block q) i)
  have hC : Γ ⊢[PRAAx] C ≐ rawTable A q (totientT q) :=
    (congrSnd read).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] liftRaw (rawTable A q (totientT q)) q Q ≐ liftRaw C q Q
  ipra_congr (liftRaw (var 0) (var 1) (var 2) : PTm 3)
    with [hC.eqSymm, .eqRefl q, .eqRefl Q] using [subst_liftRaw]

private theorem lift_stored (q Q i : PTm n) {A : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (count q)) (read : Γ ⊢[PRAAx] A ≐ rawAt q i) :
    Γ ⊢[PRAAx] liftCode q Q A ≐ changedRaw q Q i :=
  (code_congr q Q read).eqTrans (lift_block q Q i _ (block_entry q i hi))

private theorem retained_lift_laws (q Q i : PTm n) {A : PTm n}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hd : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q))
    (read : Γ ⊢[PRAAx] A ≐ rawAt q i) : Γ ⊢[PRAAx] laws Q (liftCode q Q A) := by
  have e := (lift_stored q Q i hi read).eqSymm
  have source : Γ ⊢[PRAAx] laws Q (changedRaw q Q i) :=
    .andI (changedRaw_identity hq hQ hd hi) (.andI (changedRaw_support hq hQ hd hi)
      (changedRaw_product hq hQ hd hi))
  have transport := Prf.eqSubst (Γ := Γ) (Ax := PRAAx) (laws (var 0) (var 1) : Fm PTm 2)
    ![Q, changedRaw q Q i] ![Q, liftCode q Q A] (fun j => by fin_cases j; exact .eqRefl Q; exact e)
  simpa only [subst_laws, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    transport (by simpa only [subst_laws, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using source)

private theorem lift_through (q M N i : PTm n) {A : PTm n}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) (hqM : Γ ⊢[PRAAx] dvd q M)
    (hMN : Γ ⊢[PRAAx] dvd M N) (hi : Γ ⊢[PRAAx] lt i (count q))
    (read : Γ ⊢[PRAAx] A ≐ rawAt q i) :
    Γ ⊢[PRAAx] liftCode M N (liftCode q M A) ≐ changedRaw q N i :=
  (code_congr M N (lift_stored q M i hi read)).eqTrans
    ((lift_block M N (changedIndex q M i) _ (changedIndex_live hq hM hqM hi).andE₂).eqTrans
      (changed_raw_trans q M N i hq hM hN hqM hMN hi).eqSymm)

private theorem dvd_self_mul (a b : PTm n) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] dvd a (a*b) := dvd_mul' ha b (dvd_self' ha)

/-- If a retained packet induces the given retained ordinal, its actual
twist induces the actual twisted target ordinal at the product modulus. -/
theorem retained_twist_index (a q d j o : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hdodd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (ind : Γ ⊢[PRAAx] induces a j q o) :
    Γ ⊢[PRAAx] changedIndex (a*d) (q*d) (entry (table a d) j) ≐ entry (table q d) o := by
  unfold induces at ind
  ipra_rcases ind as ⟨ha, div, hj, inducing⟩
  let M := a*d
  let N := q*d
  let k := indexOfRaw d (legendreRaw d)
  let A := augmentedRaw a j
  let C := augmentedRaw q o
  have apos := Common.pos_of_one_le ha
  have qpos := Common.pos_of_one_le hq
  have dpos := Common.pos_of_two_le (prime_two hp)
  have mpos := Common.pos_mul apos dpos
  have npos := Common.pos_mul qpos dpos
  have hAM := dvd_self_mul a d apos
  have hQN := dvd_self_mul q d qpos
  have hDM := dvd_congr (mul_comm d a) (dvd_self_mul d a dpos)
  have hMN : Γ ⊢[PRAAx] dvd M N := by
    refine dvd_of_eq' mpos (w := quo q a) ?_
    exact (congrMul (eq_of_dvd' apos div) (.eqRefl d)).eqTrans (by
      change Γ ⊢[PRAAx] (a * quo q a)*d ≐ (a*d)*quo q a
      ipra_ring)
  have haC := coprime_dvd_left apos div cop
  have hj' := lt_of_lt_of_le hj (le_succ_self _)
  have ho' := lt_of_lt_of_le ho (le_succ_self _)
  have live := twist_table_live a d j ha hp hdodd haC hj'
  have hl := legendre_index_live d hp hdodd
  have sA := augmented_retained a j hj
  have sC := augmented_retained q o ho
  have LA := retained_lift_laws a M j apos mpos hAM hj sA
  have LB := retained_lift_laws d M k dpos mpos hDM hl.andE₁ hl.andE₂.eqSymm
  have left := (lift_through a M N j apos mpos npos hAM hMN hj sA).eqTrans
    (changed_raw_trans a q N j apos qpos npos div hQN hj)
  have indexEq : Γ ⊢[PRAAx] changedRaw q N (changedIndex a q j) ≐ changedRaw q N o := by
    ipra_congr (changedRaw (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl q, .eqRefl N, inducing] using [subst_changedRaw]
  have left' := left.eqTrans (indexEq.eqTrans (lift_stored q N o ho sC).eqSymm)
  have right := (lift_through d M N k dpos mpos npos hDM hMN hl.andE₁ hl.andE₂.eqSymm).eqTrans
    (lift_stored d N k hl.andE₁ hl.andE₂.eqSymm).eqSymm
  have product : Γ ⊢[PRAAx] rawProduct N (liftCode M N (liftCode a M A)) (liftCode M N (liftCode d M (legendreRaw d)))
      ≐ twistRaw q d C := by
    change Γ ⊢[PRAAx] _ ≐ rawProduct N (liftCode q N C) (liftCode d N (legendreRaw d))
    ipra_congr (rawProduct (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl N, left', right] using [subst_rawProduct]
  have e : Γ ⊢[PRAAx] changedRaw M N (entry (table a d) j) ≐ twistRaw q d C :=
    (lift_stored M N (entry (table a d) j) live.andE₁ live.andE₂.eqSymm).eqSymm.eqTrans
      ((lift_code_product M N (liftCode a M A) (liftCode d M (legendreRaw d)) mpos npos hMN LA LB).eqTrans product)
  have rank : Γ ⊢[PRAAx] changedIndex M N (entry (table a d) j) ≐ twistIndex q d o := by
    change Γ ⊢[PRAAx] indexOfRaw N (changedRaw M N (entry (table a d) j)) ≐ indexOfRaw N (twistRaw q d C)
    ipra_congr (indexOfRaw (var 0) (var 1) : PTm 2)
      with [.eqRefl N, e] using [indexOfRaw, LeanProofs.IPRA.Foundations.FilteredEnumeration.rank, subst_ap2]
  exact rank.eqTrans (table_entry q d o ho').eqSymm

/-- The literal twist of the selected inducing packet changes to the
original detector's twisted table entry. -/
theorem selected_twist_index (q d o : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hdodd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let a := conductor q o
    let j := primitiveOrdinal q o
    Γ ⊢[PRAAx] changedIndex (a*d) (q*d) (entry (table a d) j) ≐ entry (table q d) o :=
  retained_twist_index _ q d _ o hq hp hdodd cop ho (selected_induces q o (Common.pos_of_one_le hq) ho)

#print axioms retained_twist_index
#print axioms selected_twist_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistChangedLevel
