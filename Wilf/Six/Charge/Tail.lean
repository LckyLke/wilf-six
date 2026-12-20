module

public import Wilf.Six.Charge.Evaluate

/-! A symbolic comparison for the unbounded length range of a fixed profile.
The conditions on the input tables are hypotheses. No table computation is
trusted by this module. -/

@[expose] public section
open Finset
namespace Wilf.Six.Charge.Scan
open Orbits

variable {E : Entry} {f : Frame} {C : Packet} {X M : Letters} {K l h d : ℕ}

def stableAt (E : Entry) (T : Prepared) (X M : Letters) (h K l : ℕ) : Prop :=
  let P := T.schedule
  let N := (profile X M 0 0).absent
  let k := N.card
  let j := prev E.height h
  incoming P X k (l-1) h = incoming P X k (K-1) h ∧
  outgoing P X N l j = outgoing P X N K j ∧
  P.old X l j k = P.old X K j k ∧
  P.old X (l-1) h k = P.old X (K-1) h k ∧
  P.first X (l-1) h k = 0 ∧ P.first X (K-1) h k = 0 ∧
  vertex E.height E.hi X M T.fees l h = vertex E.height E.hi X M T.fees K h

theorem length_le {T : Prepared} (hk : E.p < K) (hl : K ≤ l)
    (hs : stableAt E T X M h K l)
    (hu : T.schedule.old X K (prev E.height h) (profile X M 0 0).absent.card ≤
      T.schedule.old X (K-1) h (profile X M 0 0).absent.card) :
    budget E f T X M K h d ≤ budget E f T X M l h d := by
  obtain ⟨hi,ho,ha,hb,hf,hg,hv⟩ := hs
  have hn := mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hl)) (sub_nonneg.mpr hu)
  have he : E.p + 1 - l = 0 := by omega
  have he' : E.p + 1 - K = 0 := by omega
  simp only [budget,balanceFn,he,he',ite_self,hi,ho,ha,hb,hf,hg,hv]
  linarith only [hn]

theorem mass_le {d₀ : ℕ} (hm : d₀ ≤ d)
    (hv : 0 ≤ C.plan.schedule.old X l (prev E.height h) (profile X M 0 0).absent.card) :
    delta E (support E) (light f) C.plan (profile X M l h) d₀ ≤
      delta E (support E) (light f) C.plan (profile X M l h) d := by
  induction d, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    refine ih.trans (sub_nonneg.mp ?_)
    rw [delta_step]
    apply add_nonneg _ hv
    unfold Entry.value
    positivity

/-- Only the minimum mass at the first stable length is needed. -/
theorem tail_le (hk : E.p < K) (hl : K ≤ l)
    (hs : stableAt E (prepare E C) X M h K l)
    (hu : C.plan.schedule.old X K (prev E.height h) (profile X M 0 0).absent.card ≤
      C.plan.schedule.old X (K-1) h (profile X M 0 0).absent.card)
    (hv : 0 ≤ C.plan.schedule.old X K (prev E.height h) (profile X M 0 0).absent.card)
    (hm : lowMass (profile X M l h) ≤ d) :
    delta E (support E) (light f) C.plan (profile X M K h) (lowMass (profile X M K h)) ≤
      delta E (support E) (light f) C.plan (profile X M l h) d := by
  have hmass : lowMass (profile X M K h) ≤ d := by
    refine le_trans ?_ hm
    simp only [lowMass,profile]
    by_cases he : (X ∩ M).card = X.card <;> simp [he,hl]
  apply le_trans (b := delta E (support E) (light f) C.plan (profile X M K h) d)
  · exact mass_le hmass hv
  · rw [← budget_eq,← budget_eq]
    exact length_le hk hl hs (by simpa only [prepare,cached_eq] using hu)


theorem shorten (ha : admits E f X M l h) (hk : E.p < K)
    (xs : X.card < K) (hl : K ≤ l) : admits E f X M K h := by
  refine ⟨ha.1,fun _ he => (ne_of_gt xs he).elim,?_⟩
  intro hs
  obtain ⟨ht,hb⟩ := ha.2.2 hs
  have nh : ¬ E.p ≤ leastBig (univ \ light f) X l := by
    intro ht'
    have := (ht ht').1
    omega
  have he : leastBig (univ \ light f) X l = leastBig (univ \ light f) X K := by
    unfold leastBig at nh ⊢
    split_ifs at * <;> omega
  exact ⟨fun h' => (nh (he.symm ▸ h')).elim,fun _ h' => hb (by omega) (he.symm ▸ h')⟩

def Stationary (E : Entry) (f : Frame) (C : Packet) (K : ℕ) : Prop :=
  ∀ X ∈ support E, ∀ M : Letters, added X M ⊆ links (support E) X →
    ∀ h ≤ E.height, ∀ l ≥ K, admits E f X M l h →
      stableAt E (prepare E C) X M h K l ∧
      C.plan.schedule.old X K = C.plan.schedule.old X (K-1) ∧
      0 ≤ C.plan.schedule.old X K 0 5

def Short (E : Entry) (f : Frame) (C : Packet) (K : ℕ) : Prop :=
  ∀ X ∈ support E, ∀ M : Letters, added X M ⊆ links (support E) X →
    ∀ h ≤ E.height, ∀ l ≤ K, X.card ≤ l → l+h ≤ f.cap X.card → admits E f X M l h →
    let D := profile X M l h
    let g := delta E (support E) (light f) C.plan D
    0 ≤ g (lowMass D) ∧ (l < K → 0 ≤ g (highMass D))

def Reduced (r : Record) : Prop :=
  let E := r.1.1
  let f := r.1.2
  let C := r.2
  safe E C.plan = true ∧ ∃ K : ℕ, E.p < K ∧ K ≤ 17 ∧ Stationary E f C K ∧ Short E f C K

theorem reduced_ok (r : Record) (hm : r ∈ records) (ht : Reduced r) : Pointwise r := by
  obtain ⟨⟨E,f⟩,C⟩ := r
  have ho := linked_ok (linked_of_record hm)
  obtain ⟨hs,K,hp,_,hst,hshort⟩ := ht
  intro F hf hF Y hy D hd
  have hx := support_sub hf hF hd.support
  have ha : added D.X D.absent ⊆ links (support E) D.X := by
    rw [added_eq hd]
    intro i hi
    have hh := mem_filter.mp (hd.freshAllowed hi)
    exact mem_filter.mpr ⟨hh.1,support_sub hf hF hh.2⟩
  have hh := hd.heightCap
  have hl : D.X.card ≤ D.length := hd.feasibleMass.2.1
  have hn := (Frame.fields ho).2.2.2.2.2 _ _ (card_pos.mpr (hf.nonempty _ hd.support))
    (hf.bound _ hd.support) hd.limit
  have had := admitted hF hy hd
  have hc : exactTest E f C.plan D.X D.absent D.length D.height = true := by
    simp only [exactTest,Bool.and_eq_true,decide_eq_true_eq]
    rcases lt_or_ge D.length K with hlt | hge
    · have hq := hshort _ hx _ ha _ hh _ hlt.le hl hn had
      exact ⟨hq.1,hq.2 hlt⟩
    have hxk := lt_of_le_of_lt (hf.bound _ hd.support) hp
    have base := (hshort _ hx _ ha _ hh K le_rfl hxk.le ((Nat.add_le_add_right hge _).trans hn)
      (shorten had hp hxk hge)).1
    obtain ⟨hst',heq,hz⟩ := hst _ hx _ ha _ hh _ hge had
    let k := (profile D.X D.absent 0 0).absent.card
    have h5 : k ≤ 5 := (Finset.card_le_univ _).trans (by simp [Dir])
    have hj : prev E.height D.height ≤ D.height := by unfold prev; split <;> omega
    have hv := hz.trans ((C.plan.sound E.height).old D.X K _ _ _ _
      (Nat.zero_le _) (hj.trans hh) h5 le_rfl)
    have hu : C.plan.schedule.old D.X K (prev E.height D.height) k ≤
        C.plan.schedule.old D.X (K-1) D.height k := by
      rw [heq]
      exact (C.plan.sound E.height).old _ _ _ _ _ _ hj hh le_rfl h5
    have high : lowMass (profile D.X D.absent D.length D.height) ≤
        highMass (profile D.X D.absent D.length D.height) := by
      have hh' := between hd.feasibleMass
      simpa only [lowMass,highMass,profile,old_eq hd] using hh'.1.trans hh'.2
    exact ⟨base.trans (tail_le hp hge hst' hu hv le_rfl),
      base.trans (tail_le hp hge hst' hu hv high)⟩
  simp only [exactTest,profile,old_eq hd,added_eq hd,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨hc.1.trans (delta_le hf hF hs hy D _),hc.2.trans (delta_le hf hF hs hy D _)⟩

theorem six_of_short (ht : ∀ r ∈ records, Reduced r) : StatementCheck.Plain 6 :=
  six_of_pointwise fun r hr => reduced_ok r hr (ht r hr)

end Wilf.Six.Charge.Scan
