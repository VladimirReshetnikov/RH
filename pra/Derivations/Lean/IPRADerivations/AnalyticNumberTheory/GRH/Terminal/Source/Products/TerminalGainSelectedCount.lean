import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPartnerCount
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceMembership

/-! Count the selected partners of class-one places by summing over
the actual distinct selected list first. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainSelectedCount

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.SumTactics (sum_const_of)
open TerminalOriginalPrimeGain (selected partnerAt)
open TerminalOriginalPrimeGainSum (unitMask classOneMask subst_classOneMask subst_selected)
open TerminalGainPlaceMembership (distinct visit_at exact_count)
open TerminalGainPartnerCount (cell subst_cell data subst_data body_at)
open private visit from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain

variable {n : ℕ} {Γ : List (Fm PTm n)}

def members (q Q places : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift places)) ⟶
    lt (entry (Syn.shift places) (var 0)) (Syn.shift Q) ⋏
      gcd (entry (Syn.shift places) (var 0)) (Syn.shift Q) ≐ one ⋏
      rem (entry (Syn.shift places) (var 0)+one) (Syn.shift q) ≐ zero)

private def matrix : PTm 3 :=
  let z := var 2
  cell (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (var 0)
    (entry (sndT (sndT z)) (var 1))

private theorem matrix_at (q Q j places τ i : PTm n) :
    Γ ⊢[PRAAx] inst3 matrix τ i (data q Q j places) ≐ cell q Q j τ (entry places i) := by
  ipra_eval [matrix,data,subst_cell,subst_entry]

private def mask (q Q τ : PTm n) := unitMask Q τ*classOneMask q τ

private theorem subst_mask {m : ℕ} (σ : Fin n → PTm m) (q Q τ : PTm n) :
    Syn.subst σ (mask q Q τ) = mask (Syn.subst σ q) (Syn.subst σ Q) (Syn.subst σ τ) := by
  simp only [mask,subst_classOneMask,unitMask,gcd,subst_ex2,subst_eqb,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,one]

private theorem subst_partner {m : ℕ} (σ : Fin n → PTm m) (Q j τ : PTm n) :
    Syn.subst σ (partnerAt Q j τ) = partnerAt (Syn.subst σ Q) (Syn.subst σ j) (Syn.subst σ τ) := by
  simp only [partnerAt,gcd,subst_ex2,rem,subst_ap2,subst_eqb,PTm.subst_mul,PTm.subst_add,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,one]

private theorem row_at (q Q j places τ : PTm n) (inj : Γ ⊢[PRAAx] distinct places) :
    Γ ⊢[PRAAx] inst2 (oB matrix) τ (pairT (length places) (data q Q j places)) ≐
      mask q Q τ*selected places (partnerAt Q j τ) := by
  let z := data q Q j places
  let P := partnerAt Q j τ
  let L := length places
  let C := mask q Q τ
  refine (oB_at matrix τ L z).eqTrans ?_
  have scaled := sum_scale_bounded (Γ := Γ) (rowB matrix) visit L C (pairT places P) (pairT τ z) (by
    ipra_enter [_inside] using [z,P,L,C,subst_data,subst_partner,subst_mask,length,subst_fstT]
    let Δ := lt (var 0) (length (Syn.shift places))::Γ.map Fm.shift
    let sh (t : PTm n) := Syn.shift t
    let z' := data (sh q) (sh Q) (sh j) (sh places)
    let p := partnerAt (sh Q) (sh j) (sh τ)
    let r := entry (sh places) (var 0)
    rw [inst2_rowB]
    have first := (congrInst3 matrix (fst_pair (Γ := Δ) (sh τ) z') (.eqRefl _) (snd_pair (sh τ) z')).eqTrans
      (matrix_at (sh q) (sh Q) (sh j) (sh places) (sh τ) (var 0))
    have swap : Δ ⊢[PRAAx] eqb p r ≐ eqb r p := by
      unfold eqb
      exact congrMonus (.eqRefl _) (add_comm _ _)
    exact first.eqTrans (congrMul (.eqRefl _) (swap.eqTrans (visit_at (sh places) p (var 0)).eqSymm)))
  exact scaled.eqTrans (congrMul (.eqRefl _) (exact_count places P inj))

private theorem column_at (q Q j places i : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (hQ : Γ ⊢[PRAAx] le two Q)
    (div : Γ ⊢[PRAAx] dvd q Q)
    (unitLift : Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j Q ≐ one)
    (chosen : Γ ⊢[PRAAx] lt (entry places i) Q ⋏ gcd (entry places i) Q ≐ one ⋏
      rem (entry places i+one) q ≐ zero) :
    Γ ⊢[PRAAx] inst2 (pB matrix) i (pairT Q (data q Q j places)) ≐ classOneMask q j := by
  let r := entry places i
  let z := data q Q j places
  refine (pB_at matrix i Q z).eqTrans ?_
  refine (sum_congr_bounded (colB matrix) TerminalGainPartnerCount.body (pairT i z) (data q Q j r) Q ?_).eqTrans
    (TerminalGainPartnerCount.count q Q j r hq hQ div chosen.andE₁ unitLift chosen.andE₂.andE₁ chosen.andE₂.andE₂)
  ipra_enter [_inside] using [r,z,subst_entry,subst_data]
  let Δ := lt (var 0) (Syn.shift Q)::Γ.map Fm.shift
  let sh (t : PTm n) := Syn.shift t
  let z' := data (sh q) (sh Q) (sh j) (sh places)
  rw [inst2_colB]
  exact (congrInst3 matrix (.eqRefl _) (fst_pair (Γ := Δ) (sh i) z') (snd_pair (sh i) z')).eqTrans
    ((matrix_at (sh q) (sh Q) (sh j) (sh places) (var 0) (sh i)).eqTrans
      (body_at (sh q) (sh Q) (sh j) (var 0) (entry (sh places) (sh i))).eqSymm)

private def marked (q Q j places τ : PTm n) :=
  mask q Q τ*selected places (partnerAt Q j τ)

ipra_subst marked [subst_mask,subst_selected,subst_partner]

def body : PTm 2 :=
  let z := var 1
  marked (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (sndT (sndT z)) (var 0)

private theorem body_read (q Q j places τ : PTm n) :
    Γ ⊢[PRAAx] inst2 body τ (data q Q j places) ≐ marked q Q j places τ := by
  ipra_eval [body,subst_marked]
  dsimp only [data]
  ipra_pair_simp

/-- The only counted class-one partners are the selected places, once
each, and the whole count is gated by the original base class of j. -/
theorem exact_count (q Q j places : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd q Q)
    (unitLift : Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j Q ≐ one)
    (injective : Γ ⊢[PRAAx] distinct places) (selectedRows : Γ ⊢[PRAAx] members q Q places) :
    Γ ⊢[PRAAx] ap2 (sumF body) Q (data q Q j places) ≐ length places*classOneMask q j := by
  let L := length places
  let z := data q Q j places
  have first := sum_congr_bounded (Γ := Γ) body (oB matrix) z (pairT L z) Q (by
    ipra_enter [_inside] with [injective]
      using [z,L,subst_fstT,length,subst_data,TerminalGainPlaceMembership.subst_distinct]
    exact (body_read (Syn.shift q) (Syn.shift Q) (Syn.shift j) (Syn.shift places) (var 0)).eqTrans
      (row_at (Syn.shift q) (Syn.shift Q) (Syn.shift j) (Syn.shift places) (var 0) injective).eqSymm)
  refine first.eqTrans ((fubini matrix Q L z).eqTrans ?_)
  apply sum_const_of
  have lift := TerminalGainPartnerCount.shift_unit_lift q Q j unitLift
  ipra_enter [inside] with [hq,hQ,div]
    using [L,z,subst_fstT,length,subst_data,subst_classOneMask,rem,TerminalGainPartnerCount.subst_gcd,subst_ap2]
  have read := selectedRows.allOpen.wk.impE inside
  exact column_at (Syn.shift q) (Syn.shift Q) (Syn.shift j) (Syn.shift places) (var 0) hq hQ div lift.wk
    (by simpa only [Syn.shift,members,length,subst_fstT,subst_entry,TerminalGainPartnerCount.subst_gcd,subst_ap2,
      PTm.subst_add,PTm.subst_succ,PTm.subst_zero] using read)

#print axioms exact_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainSelectedCount
