# Lean 4 toolchain for the Fermat project. Sources are bind-mounted at /work;
# .lake (Mathlib + build cache) lives in a named volume so it sits on a Linux fs.
FROM ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends \
      curl git ca-certificates python3 pari-gp && rm -rf /var/lib/apt/lists/*
RUN curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
ENV PATH="/root/.elan/bin:${PATH}"
WORKDIR /work
CMD ["sleep", "infinity"]
