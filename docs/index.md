---
layout: default
---
# Descent notes

<p class="tagline">{{ site.tagline }}</p>

The question of the project: how far toward Fermat's Last Theorem can one get with tools
Fermat had, and what does that say about his claim to have had a proof? Everything claimed as
proved is checked by Lean 4 with Mathlib. The [repository]({{ site.repository }}) has the proofs,
the full research journal and the list of what is still to be tried.

These notes are the less formal companion: after each run of work, what happened, what was
surprising, what went wrong, and where it seems worth looking next.

**Where things stand** (as of the latest entry)

| Kind of proof | Exponents done | First open exponent |
|---|---|---|
| With Fermat's tools (whole numbers, descent, forms) | 3 to 10 | 11 |
| With number systems built from whole numbers | 3 to 18 | 19 |
| With borrowed 19th-century theorems (Mathlib's number fields) | 3 to 36 | 37 |

Case I (no variable divisible by the exponent) is proved for every prime exponent below
1,000,000. No proof of the full theorem by these means was found, and none is expected.

## Entries

<ul class="entries">
{% for post in site.posts %}
  <li>
    <p class="meta">{{ post.date | date: "%-d %B %Y" }}{% if post.journal %} · journal entries {{ post.journal }}{% endif %}</p>
    <h2><a href="{{ post.url | relative_url }}">{{ post.title }}</a></h2>
    <p>{{ post.summary }}</p>
  </li>
{% endfor %}
</ul>

Earlier rounds (entries 1 to 32 of the journal) were not written up here; they are in
[`JOURNAL.md`]({{ site.repository }}/blob/main/JOURNAL.md).
