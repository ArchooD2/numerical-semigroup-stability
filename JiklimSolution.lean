
import Mathlib

def GapValid (G : Finset ℕ) : Prop :=
  0 ∉ G ∧
  ∀ a b : ℕ, a ∉ G → b ∉ G → a + b ∉ G

def FourthStep (G H : Finset ℕ) : Prop :=
  ∃ m f : ℕ,
    0 < m ∧ m ∉ G ∧
    (∀ x : ℕ, 0 < x → x < m → x ∈ G) ∧
    m + 3 ≤ G.card ∧
    f ∈ G ∧
    (G.filter (fun x => f < x)).card = 3 ∧
    H = insert m (G.erase f)

-- The conjectured local property
theorem jiklim_step
    (A B C D : Finset ℕ)
    (hA : GapValid A)
    (hB : GapValid B)
    (hC : GapValid C)
    (hAB : FourthStep A B)
    (hBC : FourthStep B C)
    (hCD : FourthStep C D) :
    GapValid D := by
  obtain ⟨m₁, f₁, hm₁, hnm₁, hmin₁, hg₁, hf₁, hr₁, he₁⟩ := hAB
  obtain ⟨m₂, f₂, hm₂, hnm₂, hmin₂, hg₂, hf₂, hr₂, he₂⟩ := hBC
  obtain ⟨m₃, f₃, hm₃, hnm₃, hmin₃, hg₃, hf₃, hr₃, he₃⟩ := hCD
  unfold GapValid at *
  constructor
  · simp [he₃, Nat.ne_of_lt hm₃, hC.1]
  · intro a b ha hb hbad
    simp only [he₃, Finset.mem_insert,
      Finset.mem_erase, not_or] at ha hb hbad
    have hgt : m₃ < f₃ := by
      by_contra hn
      have hne : f₃ ≠ m₃ := by
        intro h
        exact hnm₃ (h ▸ hf₃)
      have hlt : f₃ < m₃ := by omega
      have hs : C ⊆
          Finset.Icc 1 f₃ ∪
          C.filter (fun x => f₃ < x) := by
        intro x hx
        have hx0 : x ≠ 0 := by
          intro h
          subst x
          exact hC.1 hx
        by_cases h : f₃ < x
        · simp [hx, h]
        · simp [hx, h, show 1 ≤ x by omega,
                show x ≤ f₃ by omega]
      have hc := Finset.card_le_card hs
      have hu := Finset.card_union_le
        (Finset.Icc 1 f₃)
        (C.filter (fun x => f₃ < x))
      have hi : (Finset.Icc 1 f₃).card = f₃ := by
        simp [Nat.card_Icc]
      rw [hi, hr₃] at hu
      omega
    rcases hbad with hsum | ⟨hne, hsum⟩
    · have ha_ne := ha.1
      have hb_ne := hb.1
      exact ha.2 ⟨by omega,
        hmin₃ a (by omega) (by omega)⟩
    · have haC : a ≠ f₃ → a ∉ C := by
        intro hn hm
        exact ha.2 ⟨hn, hm⟩
      have hbC : b ≠ f₃ → b ∉ C := by
        intro hn hm
        exact hb.2 ⟨hn, hm⟩
      have hor : a = f₃ ∨ b = f₃ := by
        by_contra! h
        exact hC.2 a b (haC h.1) (hbC h.2) hsum
      obtain ⟨x, hxpos, hxne, hxC, hxsum⟩ :
          ∃ x : ℕ,
            0 < x ∧ x ≠ m₃ ∧
            (x ≠ f₃ → x ∉ C) ∧
            f₃ + x ∈ C := by
        rcases hor with h | h
        · subst a
          exact ⟨b, by omega, hb.1, hbC, hsum⟩
        · subst b
          exact ⟨a, by omega, ha.1, haC,
            by simpa [Nat.add_comm] using hsum⟩
      have hxgt : m₃ < x := by
        by_contra h
        have hxlt : x < m₃ := by omega
        exact hxC (by omega)
          (hmin₃ x hxpos hxlt)

      have hgap₃ : f₃ + x - m₃ ∈ C := by
        by_contra h
        have hc :=
          hC.2 m₃ (f₃ + x - m₃) hnm₃ h
        have heq :
            m₃ + (f₃ + x - m₃) = f₃ + x := by omega
        rw [heq] at hc
        exact hc hxsum

      have habove : f₃ < f₃ + x - m₃ := by omega
      have rank_gt (G : Finset ℕ) (m f : ℕ)
          (hz : 0 ∉ G) (hnm : m ∉ G)
          (hg : m + 3 ≤ G.card)
          (hf : f ∈ G)
          (hr : (G.filter (fun z => f < z)).card = 3) :
          m < f := by
        by_contra hn
        have hne : f ≠ m := by
          intro h
          exact hnm (h ▸ hf)
        have hlt : f < m := by omega
        have hs : G ⊆ Finset.Icc 1 f ∪
            G.filter (fun z => f < z) := by
          intro z hzG
          have hz0 : z ≠ 0 := by
            intro h
            subst z
            exact hz hzG
          by_cases h : f < z
          · simp [hzG, h]
          · simp [hzG, h, show 1 ≤ z by omega,
                  show z ≤ f by omega]
        have hc := Finset.card_le_card hs
        have hu := Finset.card_union_le
          (Finset.Icc 1 f)
          (G.filter (fun z => f < z))
        have hi : (Finset.Icc 1 f).card = f := by
          simp [Nat.card_Icc]
        rw [hi, hr] at hu
        omega

      have hgt₁ := rank_gt A m₁ f₁
        hA.1 hnm₁ hg₁ hf₁ hr₁
      have hgt₂ := rank_gt B m₂ f₂
        hB.1 hnm₂ hg₂ hf₂ hr₂

      have hm12 : m₁ < m₂ := by
        by_contra hn
        apply hnm₂
        rw [he₁]
        by_cases h : m₂ = m₁
        · simp [h]
        · have hz := hmin₁ m₂ hm₂ (by omega)
          simp [hz, show m₂ ≠ f₁ by omega]

      have hm23 : m₂ < m₃ := by
        by_contra hn
        apply hnm₃
        rw [he₂]
        by_cases h : m₃ = m₂
        · simp [h]
        · have hz := hmin₂ m₃ hm₃ (by omega)
          simp [hz, show m₃ ≠ f₂ by omega]

      have preserve_top (G H : Finset ℕ)
          (m f q : ℕ)
          (hmf : m < f)
          (he : H = insert m (G.erase f))
          (hq : q ∈ H)
          (hr : (G.filter (fun z => f < z)).card = 3)
          (hrq : (H.filter (fun z => q < z)).card = 3) :
          G.filter (fun z => f < z) =
            H.filter (fun z => q < z) := by
        have hab :
            H.filter (fun z => f < z) =
              G.filter (fun z => f < z) := by
          ext z
          by_cases hz : f < z
          · simp [he, hz, show z ≠ m by omega,
                  show z ≠ f by omega]
          · simp [hz]
        have hc :
            (H.filter (fun z => f < z)).card = 3 := by
          rw [hab, hr]
        have hfH : f ∉ H := by
          simp [he, show f ≠ m by omega]
        have hqf : q < f := by
          by_contra hn
          have hne : q ≠ f := by
            intro h
            exact hfH (h ▸ hq)
          have hlt : f < q := by omega
          have hs : H.filter (fun z => q < z) ⊆
              H.filter (fun z => f < z) := by
            intro z hz
            obtain ⟨hzH, hzq⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hzH, by omega⟩
          have heq := Finset.eq_of_subset_of_card_le hs
            (by omega)
          have hbad : q ∈ H.filter (fun z => f < z) :=
            Finset.mem_filter.mpr ⟨hq, hlt⟩
          rw [← heq] at hbad
          exact (lt_irrefl q) (Finset.mem_filter.mp hbad).2
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rw [← hab] at hz
          obtain ⟨hzH, hzf⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzH, by omega⟩
        · omega

      have htop12 := preserve_top A B m₁ f₁ f₂
        hgt₁ he₁ hf₂ hr₁ hr₂

      have htop23 := preserve_top B C m₂ f₂ f₃
        hgt₂ he₂ hf₃ hr₂ hr₃

      have hyTop :
          f₃ + x ∈ C.filter (fun z => f₃ < z) :=
        Finset.mem_filter.mpr ⟨hxsum, by omega⟩

      have hlowTop :
          f₃ + x - m₃ ∈ C.filter (fun z => f₃ < z) :=
        Finset.mem_filter.mpr ⟨hgap₃, habove⟩

      have hyA :
          f₃ + x ∈ A.filter (fun z => f₁ < z) := by
        rw [htop12, htop23]
        exact hyTop

      have hyB :
          f₃ + x ∈ B.filter (fun z => f₂ < z) := by
        rw [htop23]
        exact hyTop

      have hlowA :
          f₃ + x - m₃ ∈ A.filter (fun z => f₁ < z) := by
        rw [htop12, htop23]
        exact hlowTop

      have hlowB :
          f₃ + x - m₃ ∈ B.filter (fun z => f₂ < z) := by
        rw [htop23]
        exact hlowTop

      have hgap₁ : f₃ + x - m₁ ∈ A := by
        by_contra h
        have hc := hA.2 m₁ (f₃ + x - m₁) hnm₁ h
        have heq :
            m₁ + (f₃ + x - m₁) = f₃ + x := by omega
        rw [heq] at hc
        exact hc (Finset.mem_filter.mp hyA).1

      have hgap₂ : f₃ + x - m₂ ∈ B := by
        by_contra h
        have hc := hB.2 m₂ (f₃ + x - m₂) hnm₂ h
        have heq :
            m₂ + (f₃ + x - m₂) = f₃ + x := by omega
        rw [heq] at hc
        exact hc (Finset.mem_filter.mp hyB).1

      have ht₁ :
          f₃ + x - m₁ ∈ C.filter (fun z => f₃ < z) := by
        rw [← htop23, ← htop12]
        have hl := (Finset.mem_filter.mp hlowA).2
        exact Finset.mem_filter.mpr ⟨hgap₁, by omega⟩

      have ht₂ :
          f₃ + x - m₂ ∈ C.filter (fun z => f₃ < z) := by
        rw [← htop23]
        have hl := (Finset.mem_filter.mp hlowB).2
        exact Finset.mem_filter.mpr ⟨hgap₂, by omega⟩

      let K : Finset ℕ :=
        {f₃ + x, f₃ + x - m₁, f₃ + x - m₂,
          f₃ + x - m₃}

      have hs : K ⊆ C.filter (fun z => f₃ < z) := by
        intro z hz
        simp only [K, Finset.mem_insert,
          Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hyTop
        · exact ht₁
        · exact ht₂
        · exact hlowTop

      have h01 : f₃ + x ≠ f₃ + x - m₁ := by omega
      have h02 : f₃ + x ≠ f₃ + x - m₂ := by omega
      have h03 : f₃ + x ≠ f₃ + x - m₃ := by omega
      have h12 : f₃ + x - m₁ ≠ f₃ + x - m₂ := by omega
      have h13 : f₃ + x - m₁ ≠ f₃ + x - m₃ := by omega
      have h23 : f₃ + x - m₂ ≠ f₃ + x - m₃ := by omega

      have hk : K.card = 4 := by
        simp [K, Finset.card_insert_of_notMem,
          h01, h02, h03, h12, h13, h23]

      have hc := Finset.card_le_card hs
      rw [hk, hr₃] at hc
      omega
theorem jiklim_stability
    (G : ℕ → Finset ℕ)
    (N : ℕ)
    (steps : ∀ i < N, FourthStep (G i) (G (i + 1)))
    (h0 : GapValid (G 0))
    (h1 : GapValid (G 1))
    (h2 : GapValid (G 2)) :
    ∀ n ≤ N, GapValid (G n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hs : n < 3
    · interval_cases n <;> assumption
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 3 :=
        ⟨n - 3, by omega⟩
      exact jiklim_step
        (G j) (G (j + 1)) (G (j + 2)) (G (j + 3))
        (ih j (by omega) (by omega))
        (ih (j + 1) (by omega) (by omega))
        (ih (j + 2) (by omega) (by omega))
        (steps j (by omega))
        (steps (j + 1) (by omega))
        (steps (j + 2) (by omega))


structure RankedStep
    (r : ℕ) (G H : Finset ℕ) (m f : ℕ) : Prop where
  mpos : 0 < m
  mnot : m ∉ G
  mmin : ∀ x : ℕ, 0 < x → x < m → x ∈ G
  domain : m + r ≤ G.card
  fmem : f ∈ G
  rank : (G.filter (fun z => f < z)).card = r
  transform : H = insert m (G.erase f)

def TopGaps (G : Finset ℕ) (f : ℕ) : Finset ℕ :=
  G.filter (fun z => f < z)

theorem ranked_gt
    {r m f : ℕ} {G H : Finset ℕ}
    (hv : GapValid G)
    (s : RankedStep r G H m f) :
    m < f := by
  by_contra hn
  have hne : f ≠ m := by
    intro h
    exact s.mnot (h ▸ s.fmem)
  have hlt : f < m := by omega
  have hs : G ⊆ Finset.Icc 1 f ∪
      G.filter (fun z => f < z) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      exact hv.1 hz
    by_cases h : f < z
    · simp [hz, h]
    · simp [hz, h, show 1 ≤ z by omega,
            show z ≤ f by omega]
  have hc := Finset.card_le_card hs
  have hu := Finset.card_union_le
    (Finset.Icc 1 f)
    (G.filter (fun z => f < z))
  have hi : (Finset.Icc 1 f).card = f := by
    simp [Nat.card_Icc]
  rw [hi, s.rank] at hu
  have hd := s.domain
  omega

theorem ranked_mono
    {r m f m' f' : ℕ}
    {G H I : Finset ℕ}
    (hv : GapValid G)
    (s : RankedStep r G H m f)
    (t : RankedStep r H I m' f') :
    m < m' := by
  have hgt := ranked_gt hv s
  have hpos := t.mpos
  by_contra hn
  apply t.mnot
  rw [s.transform]
  by_cases h : m' = m
  · simp [h]
  · have hz := s.mmin m' hpos (by omega)
    simp [hz, show m' ≠ f by omega]

theorem ranked_top_invariant
    {r m f m' f' : ℕ}
    {G H I : Finset ℕ}
    (hv : GapValid G)
    (s : RankedStep r G H m f)
    (t : RankedStep r H I m' f') :
    TopGaps G f = TopGaps H f' := by
  unfold TopGaps
  have hmf := ranked_gt hv s
  have hab :
      H.filter (fun z => f < z) =
      G.filter (fun z => f < z) := by
    ext z
    by_cases hz : f < z
    · simp [s.transform, hz,
            show z ≠ m by omega,
            show z ≠ f by omega]
    · simp [hz]
  have hc :
      (H.filter (fun z => f < z)).card = r := by
    rw [hab, s.rank]
  have hfH : f ∉ H := by
    simp [s.transform, show f ≠ m by omega]
  have hqf : f' < f := by
    by_contra hn
    have hne : f' ≠ f := by
      intro h
      exact hfH (h ▸ t.fmem)
    have hlt : f < f' := by omega
    have hs :
        H.filter (fun z => f' < z) ⊆
        H.filter (fun z => f < z) := by
      intro z hz
      obtain ⟨hzH, hzq⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzH, by omega⟩
    have heq := Finset.eq_of_subset_of_card_le hs
      (by rw [hc, t.rank])
    have hbad : f' ∈ H.filter (fun z => f < z) :=
      Finset.mem_filter.mpr ⟨t.fmem, hlt⟩
    rw [← heq] at hbad
    exact (lt_irrefl f') (Finset.mem_filter.mp hbad).2
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rw [← hab] at hz
    obtain ⟨hzH, hzf⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzH, by omega⟩
  · rw [t.rank, s.rank]

theorem ranked_failure
    {r m f : ℕ} {G H : Finset ℕ}
    (hv : GapValid G)
    (s : RankedStep r G H m f)
    (hbad : ¬ GapValid H) :
    ∃ y : ℕ, y ∈ TopGaps G f ∧
      y - m ∈ TopGaps G f := by
  have hgt := ranked_gt hv s
  have h0 : 0 ∉ H := by
    simp [s.transform, Nat.ne_of_lt s.mpos, hv.1]

  have hc : ¬ (∀ a b : ℕ,
      a ∉ H → b ∉ H → a + b ∉ H) :=
    fun h => hbad ⟨h0, h⟩

  push Not at hc
  obtain ⟨a, b, ha, hb, hab⟩ := hc

  simp only [s.transform, Finset.mem_insert,
    Finset.mem_erase, not_or] at ha hb hab

  rcases hab with hsum | ⟨hne, hsum⟩

  · have ha_ne := ha.1
    have hb_ne := hb.1
    exact False.elim
      (ha.2 ⟨by omega, s.mmin a (by omega) (by omega)⟩)

  · have haG : a ≠ f → a ∉ G := by
      intro hn hm
      exact ha.2 ⟨hn, hm⟩

    have hbG : b ≠ f → b ∉ G := by
      intro hn hm
      exact hb.2 ⟨hn, hm⟩

    have hor : a = f ∨ b = f := by
      by_contra! h
      exact hv.2 a b (haG h.1) (hbG h.2) hsum

    obtain ⟨x, hxpos, hxne, hxG, hxsum⟩ :
        ∃ x : ℕ,
          0 < x ∧ x ≠ m ∧
          (x ≠ f → x ∉ G) ∧ f + x ∈ G := by
      rcases hor with h | h
      · subst a
        exact ⟨b, by omega, hb.1, hbG, hsum⟩
      · subst b
        exact ⟨a, by omega, ha.1, haG,
          by simpa [Nat.add_comm] using hsum⟩

    have hxgt : m < x := by
      by_contra h
      have hxlt : x < m := by omega
      exact hxG (by omega) (s.mmin x hxpos hxlt)

    have hgap : f + x - m ∈ G := by
      by_contra h
      have hcontra := hv.2 m (f + x - m) s.mnot h
      have heq : m + (f + x - m) = f + x := by omega
      rw [heq] at hcontra
      exact hcontra hxsum

    exact ⟨f + x,
      Finset.mem_filter.mpr ⟨hxsum, by omega⟩,
      Finset.mem_filter.mpr ⟨hgap, by omega⟩⟩

theorem jiklim_general_step
    (n : ℕ)
    (G : ℕ → Finset ℕ)
    (m f : ℕ → ℕ)
    (hv : ∀ i ≤ n, GapValid (G i))
    (steps : ∀ i ≤ n,
      RankedStep (n + 1) (G i) (G (i + 1)) (m i) (f i)) :
    GapValid (G (n + 1)) := by
  by_contra hbad

  obtain ⟨y, hy, hlow⟩ :=
    ranked_failure (hv n le_rfl) (steps n le_rfl) hbad

  have htop0 : ∀ i ≤ n,
      TopGaps (G 0) (f 0) = TopGaps (G i) (f i) := by
    intro i
    induction i with
    | zero =>
      intro hi
      rfl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans
        (ranked_top_invariant
          (hv i (by omega))
          (steps i (by omega))
          (steps (i + 1) (by omega)))

  have htop : ∀ i ≤ n,
      TopGaps (G i) (f i) = TopGaps (G n) (f n) := by
    intro i hi
    exact (htop0 i hi).symm.trans (htop0 n le_rfl)

  have hmono : ∀ i j, i < j → j ≤ n → m i < m j := by
    intro i j
    induction j with
    | zero =>
      intro hij hj
      omega
    | succ j ih =>
      intro hij hj
      have hstep := ranked_mono
        (hv j (by omega))
        (steps j (by omega))
        (steps (j + 1) (by omega))
      by_cases he : i = j
      · simpa [he] using hstep
      · exact lt_trans (ih (by omega) (by omega)) hstep

  have hmle : ∀ i ≤ n, m i ≤ m n := by
    intro i hi
    by_cases he : i = n
    · simp [he]
    · exact le_of_lt (hmono i n (by omega) le_rfl)

  have hlowlt := (Finset.mem_filter.mp hlow).2
  have hmy : m n ≤ y := by omega

  let T := TopGaps (G n) (f n)

  have hall : ∀ i ≤ n, y - m i ∈ T := by
    intro i hi

    have hyi : y ∈ TopGaps (G i) (f i) := by
      rw [htop i hi]
      exact hy

    have hlowi : y - m n ∈ TopGaps (G i) (f i) := by
      rw [htop i hi]
      exact hlow

    have hmi := hmle i hi

    have hmem : y - m i ∈ G i := by
      by_contra hh
      have hcontra := (hv i hi).2
        (m i) (y - m i) (steps i hi).mnot hh
      have heq : m i + (y - m i) = y := by omega
      rw [heq] at hcontra
      exact hcontra (Finset.mem_filter.mp hyi).1

    have hfi := (Finset.mem_filter.mp hlowi).2

    have ht : y - m i ∈ TopGaps (G i) (f i) :=
      Finset.mem_filter.mpr ⟨hmem, by omega⟩

    rw [htop i hi] at ht
    exact ht

  let e : Fin (n + 1) ↪ ℕ :=
    ⟨fun i => y - m i.val, by
      intro i j heq
      apply Fin.ext
      have hi : i.val ≤ n := by
        have h := i.isLt
        omega
      have hj : j.val ≤ n := by
        have h := j.isLt
        omega
      have him := hmle i.val hi
      have hjm := hmle j.val hj
      change y - m i.val = y - m j.val at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hlt := hmono i.val j.val h hj
        omega
      · have hlt := hmono j.val i.val h hi
        omega⟩

  let K : Finset ℕ := Finset.univ.map e

  have hK : K ⊆ T := by
    intro z hz
    change z ∈ Finset.univ.map e at hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact hall i.val (by
      have h := i.isLt
      omega)

  have hyNot : y ∉ K := by
    intro hz
    change y ∈ Finset.univ.map e at hz
    obtain ⟨i, _, heq⟩ := Finset.mem_map.mp hz
    change y - m i.val = y at heq
    have hi : i.val ≤ n := by
      have h := i.isLt
      omega
    have hp := (steps i.val hi).mpos
    omega

  have hcardK : K.card = n + 1 := by
    simp [K]

  have hs : insert y K ⊆ T := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hy
    · exact hK hz

  have htcard : T.card = n + 1 :=
    (steps n le_rfl).rank

  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hyNot,
      hcardK, htcard] at hc
  omega

#print axioms jiklim_general_step

theorem jiklim_general_stability
    (n N : ℕ)
    (G : ℕ → Finset ℕ)
    (m f : ℕ → ℕ)
    (steps : ∀ i < N,
      RankedStep (n + 1)
        (G i) (G (i + 1)) (m i) (f i))
    (hv0 : ∀ i ≤ n, GapValid (G i)) :
    ∀ j ≤ N, GapValid (G j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hbase : j ≤ n
    · exact hv0 j hbase
    · let a := j - (n + 1)
      have ha : a + (n + 1) = j := by
        dsimp [a]
        omega
      have hres : GapValid (G (a + (n + 1))) := by
        apply jiklim_general_step n
          (fun i => G (a + i))
          (fun i => m (a + i))
          (fun i => f (a + i))
        · intro i hi
          exact ih (a + i) (by omega) (by omega)
        · intro i hi
          simpa only [Nat.add_assoc] using
            steps (a + i) (by omega)
      rw [ha] at hres
      exact hres

#print axioms jiklim_general_stability

-- Sharpness: a closed formula for the entire counterexample orbit.
def SharpGaps (t i : ℕ) : Finset ℕ :=
  insert (12 * t + 8)
    ((Finset.Icc 1 (4 * t + 2 + i) ∪
      Finset.Icc (5 * t + 4) (7 * t + 4 - i)) ∪
      Finset.Icc (7 * t + 5) (8 * t + 5))

theorem sharp_mem (t i x : ℕ) :
    x ∈ SharpGaps t i ↔
      x = 12 * t + 8 ∨
        (((1 ≤ x ∧ x ≤ 4 * t + 2 + i) ∨
          (5 * t + 4 ≤ x ∧ x ≤ 7 * t + 4 - i)) ∨
          (7 * t + 5 ≤ x ∧ x ≤ 8 * t + 5)) := by
  simp only [SharpGaps, Finset.mem_insert, Finset.mem_union,
    Finset.mem_Icc]

theorem sharp_valid (t i : ℕ) (hi : i ≤ t) :
    GapValid (SharpGaps t i) := by
  constructor
  · rw [sharp_mem]
    omega
  · intro a b ha hb hab
    by_cases ha0 : a = 0
    · subst a
      exact hb (by simpa using hab)
    by_cases hb0 : b = 0
    · subst b
      exact ha (by simpa using hab)
    rw [sharp_mem] at ha hb hab
    omega

theorem sharp_card (t i : ℕ) (hi : i ≤ t) :
    (SharpGaps t i).card = 7 * t + 5 := by
  let A := Finset.Icc (1 : ℕ) (4 * t + 2 + i)
  let B := Finset.Icc (5 * t + 4) (7 * t + 4 - i)
  let C := Finset.Icc (7 * t + 5) (8 * t + 5)
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [A, Finset.mem_Icc] at hx
    simp only [B, Finset.mem_Icc] at hy
    omega
  have hABC : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [A, B, Finset.mem_union, Finset.mem_Icc] at hx
    simp only [C, Finset.mem_Icc] at hy
    omega
  have hy : 12 * t + 8 ∉ (A ∪ B) ∪ C := by
    simp only [A, B, C, Finset.mem_union, Finset.mem_Icc]
    omega
  change (insert (12 * t + 8) ((A ∪ B) ∪ C)).card = _
  rw [Finset.card_insert_of_notMem hy,
    Finset.card_union_of_disjoint hABC,
    Finset.card_union_of_disjoint hAB]
  simp only [A, B, C, Nat.card_Icc]
  omega

theorem sharp_rank (t i : ℕ) (hi : i ≤ t) :
    ((SharpGaps t i).filter
      (fun z => 7 * t + 4 - i < z)).card = t + 2 := by
  have he : (SharpGaps t i).filter (fun z => 7 * t + 4 - i < z) =
      insert (12 * t + 8)
        (Finset.Icc (7 * t + 5) (8 * t + 5)) := by
    ext z
    simp only [Finset.mem_filter, sharp_mem, Finset.mem_insert,
      Finset.mem_Icc]
    omega
  rw [he, Finset.card_insert_of_notMem]
  · rw [Nat.card_Icc]
    omega
  · simp only [Finset.mem_Icc]
    omega

theorem sharp_step (t i : ℕ) (hi : i ≤ t) :
    RankedStep (t + 2) (SharpGaps t i) (SharpGaps t (i + 1))
      (4 * t + 3 + i) (7 * t + 4 - i) := by
  constructor
  · omega
  · rw [sharp_mem]
    omega
  · intro x hx hxm
    rw [sharp_mem]
    omega
  · rw [sharp_card t i hi]
    omega
  · rw [sharp_mem]
    omega
  · exact sharp_rank t i hi
  · ext x
    simp only [Finset.mem_insert, Finset.mem_erase, sharp_mem]
    omega

theorem sharp_failure (t : ℕ) :
    ¬ GapValid (SharpGaps t (t + 1)) := by
  intro hv
  have hne : 6 * t + 4 ∉ SharpGaps t (t + 1) := by
    rw [sharp_mem]
    omega
  have hgap : (6 * t + 4) + (6 * t + 4) ∈
      SharpGaps t (t + 1) := by
    rw [sharp_mem]
    omega
  exact hv.2 _ _ hne hne hgap

-- t successful steps, followed by a failure at step t+1.
theorem jiklim_sharpness (t : ℕ) :
    ∃ (G : ℕ → Finset ℕ) (m f : ℕ → ℕ),
      (∀ i ≤ t, GapValid (G i)) ∧
      (∀ i ≤ t, RankedStep (t + 2)
        (G i) (G (i + 1)) (m i) (f i)) ∧
      ¬ GapValid (G (t + 1)) := by
  exact ⟨SharpGaps t, fun i => 4 * t + 3 + i,
    fun i => 7 * t + 4 - i, sharp_valid t, sharp_step t,
    sharp_failure t⟩

-- The paper's convention: k is the rank counting from the largest gap.
def KthStep (k : ℕ) (G H : Finset ℕ) : Prop :=
  ∃ m f : ℕ, RankedStep (k - 1) G H m f

-- Checking the truncated prefix is equivalent to checking the whole orbit.
theorem jiklim_orbit_criterion
    (k : ℕ) (hk : 2 ≤ k)
    (G : ℕ → Finset ℕ) (N : ℕ)
    (steps : ∀ i < N, KthStep k (G i) (G (i + 1))) :
    (∀ i ≤ N, GapValid (G i)) ↔
      (∀ i ≤ N, i ≤ k - 2 → GapValid (G i)) := by
  constructor
  · intro h i hi _
    exact h i hi
  · intro h
    by_cases hN : N ≤ k - 2
    · intro i hi
      exact h i hi (by omega)
    · have hex : ∀ i : ℕ, ∃ m f : ℕ, i < N →
          RankedStep (k - 1) (G i) (G (i + 1)) m f := by
        intro i
        by_cases hi : i < N
        · obtain ⟨m, f, hs⟩ := steps i hi
          exact ⟨m, f, fun _ => hs⟩
        · exact ⟨0, 0, fun hlt => (hi hlt).elim⟩
      choose m f hm using hex
      have hr : k - 2 + 1 = k - 1 := by omega
      apply jiklim_general_stability (k - 2) N G m f
      · intro i hi
        simpa only [hr] using hm i hi
      · intro i hi
        exact h i (by omega) hi

-- A bound b is universally sufficient if testing b initial transformations
-- (or the entire orbit if shorter), including the initial gap set, suffices.
def PrefixGuarantee (k b : ℕ) : Prop :=
  ∀ (G : ℕ → Finset ℕ) (N : ℕ),
    (∀ i < N, KthStep k (G i) (G (i + 1))) →
    (∀ i ≤ N, i ≤ b → GapValid (G i)) →
    ∀ i ≤ N, GapValid (G i)

-- The exact optimal universal stability threshold.
theorem jiklim_optimal_threshold (k b : ℕ) (hk : 2 ≤ k) :
    PrefixGuarantee k b ↔ k - 2 ≤ b := by
  constructor
  · intro h
    by_contra hn
    let t := k - 3
    have ht : t + 2 = k - 1 := by
      dsimp [t]
      omega
    have hb : b ≤ t := by
      dsimp [t]
      omega
    obtain ⟨G, m, f, hv, hs, hfail⟩ := jiklim_sharpness t
    have hsteps : ∀ i < t + 1, KthStep k (G i) (G (i + 1)) := by
      intro i hi
      refine ⟨m i, f i, ?_⟩
      simpa only [ht] using hs i (by omega)
    have hp : ∀ i ≤ t + 1, i ≤ b → GapValid (G i) := by
      intro i _ hi
      exact hv i (by omega)
    exact hfail (h G (t + 1) hsteps hp (t + 1) le_rfl)
  · intro hb G N hs hv
    apply (jiklim_orbit_criterion k hk G N hs).mpr
    intro i hi hki
    exact hv i hi (by omega)

#print axioms jiklim_sharpness
#print axioms jiklim_orbit_criterion
#print axioms jiklim_optimal_threshold
