/* ForShor-Rust C11 Entrant SDK (`sdk/c/forshor_entrant.c`).
 * Zero external dependencies; compiles cleanly with `cc -std=c11 -Wall -Wextra -Werror`.
 * Builds canonical sorted-key RFC-8259 JSON requests byte-identical to Rust & Python SDKs
 * across all 15 retained ForShor-Rust boards.
 */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

typedef struct {
    char *buf;
    size_t len;
    size_t cap;
} JsonBuf;

static void jb_init(JsonBuf *jb) {
    jb->cap = 1024;
    jb->len = 0;
    jb->buf = (char *)malloc(jb->cap);
    if (!jb->buf) { fprintf(stderr, "oom\n"); exit(1); }
    jb->buf[0] = '\0';
}

static void jb_free(JsonBuf *jb) { free(jb->buf); jb->buf = NULL; jb->len = jb->cap = 0; }

static void jb_raw(JsonBuf *jb, const char *s) {
    size_t n = strlen(s);
    while (jb->len + n + 1 > jb->cap) {
        jb->cap *= 2;
        jb->buf = (char *)realloc(jb->buf, jb->cap);
        if (!jb->buf) { fprintf(stderr, "oom\n"); exit(1); }
    }
    memcpy(jb->buf + jb->len, s, n + 1);
    jb->len += n;
}

static void jb_u64(JsonBuf *jb, uint64_t v) {
    char tmp[32];
    snprintf(tmp, sizeof(tmp), "%llu", (unsigned long long)v);
    jb_raw(jb, tmp);
}

static void jb_str(JsonBuf *jb, const char *s) {
    jb_raw(jb, "\"");
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        if (*p == '"' || *p == '\\') { char e[3] = {'\\', (char)*p, '\0'}; jb_raw(jb, e); }
        else { char c[2] = {(char)*p, '\0'}; jb_raw(jb, c); }
    }
    jb_raw(jb, "\"");
}

static void jb_key(JsonBuf *jb, int *first, const char *k) {
    if (!*first) jb_raw(jb, ",");
    *first = 0;
    jb_str(jb, k);
    jb_raw(jb, ":");
}

static void jb_kv_str(JsonBuf *jb, int *f, const char *k, const char *v) { jb_key(jb, f, k); jb_str(jb, v); }
static void jb_kv_u64(JsonBuf *jb, int *f, const char *k, uint64_t v) { jb_key(jb, f, k); jb_u64(jb, v); }
static void jb_kv_bool(JsonBuf *jb, int *f, const char *k, int v) { jb_key(jb, f, k); jb_raw(jb, v ? "true" : "false"); }
static void jb_kv_raw(JsonBuf *jb, int *f, const char *k, const char *r) { jb_key(jb, f, k); jb_raw(jb, r); }

typedef struct { const char *name; void (*build)(JsonBuf *); } Fixture;

static void fx_full(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "full");
    jb_kv_str(j, &f, "head", "ba92dd9d7e4bffeb72cc149faf6f9063b971e0b3");
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_raw(j, "}");
}

static void fx_pp(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "pp");
    jb_kv_str(j, &f, "head", "ba92dd9d7e4bffeb72cc149faf6f9063b971e0b3");
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_raw(j, "}");
}

static void fx_ptp(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "ptp");
    jb_kv_str(j, &f, "head", "da980ba765b9d0d680e49a10240df426cc31de4e");
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_raw(j, "}");
}

static void fx_compose(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "compose");
    jb_kv_u64(j, &f, "contract_version", 1);
    jb_kv_raw(j, &f, "modules", "{\"m\":\"leaf\"}");
    jb_kv_str(j, &f, "readout", "semiclassical");
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_kv_raw(j, &f, "sizes", "[{\"exponents\":[10,6],\"n\":128,\"work\":427}]");
    jb_kv_raw(j, &f, "use", "{\"default\":\"m\"}");
    jb_raw(j, "}");
}

static void fx_comp_plan_qft(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "action", "evaluate_qft_readout");
    jb_kv_str(j, &f, "board", "comp_plan");
    jb_kv_str(j, &f, "claimed_assurance", "S5");
    jb_kv_bool(j, &f, "measured", 1);
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_kv_raw(j, &f, "widths", "[16]");
    jb_raw(j, "}");
}

static void fx_comp_plan_f2(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "action", "verify_trace_cert");
    jb_kv_str(j, &f, "board", "comp_plan");
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_kv_raw(j, &f, "trace", "{\"ancilla_qubits\":[2],\"claimed_assurance\":\"S5\",\"data_qubits\":[0,1],\"num_qubits\":3,\"ops\":[{\"op\":\"AND\",\"q0\":0,\"q1\":1,\"q2\":2},{\"op\":\"AND_DAGGER\",\"q0\":0,\"q1\":1,\"q2\":2}],\"require_coherent_control\":false}");
    jb_raw(j, "}");
}

static void fx_substitute(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_raw(j, &f, "before", "{\"board\":\"compose\",\"contract_version\":1,\"modules\":{\"m\":\"leaf\"},\"readout\":\"semiclassical\",\"sizes\":[{\"n\":128,\"rounds\":16,\"work\":427}],\"use\":{\"default\":\"m\"}}");
    jb_kv_str(j, &f, "board", "substitute");
    jb_kv_u64(j, &f, "contract_version", 1);
    jb_kv_str(j, &f, "name", "alt");
    jb_kv_raw(j, &f, "replacement", "{\"leaf_method\":\"signed\",\"terminal\":true}");
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_kv_str(j, &f, "site", "step1");
    jb_raw(j, "}");
}

static void fx_capabilities(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "capabilities");
    jb_kv_u64(j, &f, "contract_version", 1);
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_raw(j, "}");
}

static void fx_capabilities_v2(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "capabilities_v2");
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_raw(j, "}");
}

static void fx_qft(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "qft");
    jb_kv_str(j, &f, "driver", "classic");
    jb_kv_u64(j, &f, "m", 16);
    jb_kv_str(j, &f, "readout", "coherent");
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_kv_u64(j, &f, "width", 32);
    jb_raw(j, "}");
}

static void fx_iqft(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "iqft");
    jb_kv_raw(j, &f, "iqft", "{\"cutoff\":2,\"words\":[{\"d\":2,\"negative\":\"t\"}]}");
    jb_kv_u64(j, &f, "rounds", 8);
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_raw(j, "}");
}

static void fx_comparator(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "comparator");
    jb_kv_str(j, &f, "kind", "scratch");
    jb_kv_u64(j, &f, "n", 16);
    jb_kv_u64(j, &f, "rounds", 4);
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_kv_u64(j, &f, "work", 17);
    jb_raw(j, "}");
}

static void fx_comparator_hrs(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "comparator");
    jb_kv_str(j, &f, "claimed_assurance", "S5");
    jb_kv_str(j, &f, "kind", "hrs");
    jb_kv_u64(j, &f, "n", 16);
    jb_kv_u64(j, &f, "rounds", 4);
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_kv_u64(j, &f, "work", 17);
    jb_raw(j, "}");
}

static void fx_reference(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_u64(j, &f, "base", 2);
    jb_kv_str(j, &f, "board", "reference");
    jb_kv_u64(j, &f, "h", 2);
    jb_kv_u64(j, &f, "modulus", 15);
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_raw(j, "}");
}

static void fx_refine(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "refine");
    jb_kv_raw(j, &f, "reference", "{\"bases\":[{\"base\":2,\"invert\":false,\"width\":2},{\"base\":7,\"invert\":true,\"width\":2}],\"h\":2,\"modulus\":15,\"providers\":{\"step1\":\"literal\",\"step2\":\"literal\",\"step4\":\"literal\",\"step5\":\"literal\"}}");
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_kv_u64(j, &f, "version", 1);
    jb_raw(j, "}");
}

static void fx_word(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_u64(j, &f, "a", 1);
    jb_kv_str(j, &f, "board", "word");
    jb_kv_u64(j, &f, "d", 3);
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_kv_str(j, &f, "word", "T");
    jb_raw(j, "}");
}

static void fx_cache_stats(JsonBuf *j) {
    int f = 1; jb_raw(j, "{");
    jb_kv_str(j, &f, "board", "cache_stats");
    jb_kv_str(j, &f, "schema_version", "forshor/v1");
    jb_raw(j, "}");
}

static const Fixture FIXTURES[] = {
    {"full", fx_full},
    {"pp", fx_pp},
    {"ptp", fx_ptp},
    {"compose", fx_compose},
    {"comp_plan_qft", fx_comp_plan_qft},
    {"comp_plan_f2", fx_comp_plan_f2},
    {"substitute", fx_substitute},
    {"capabilities", fx_capabilities},
    {"capabilities_v2", fx_capabilities_v2},
    {"qft", fx_qft},
    {"iqft", fx_iqft},
    {"comparator", fx_comparator},
    {"comparator_hrs", fx_comparator_hrs},
    {"reference", fx_reference},
    {"refine", fx_refine},
    {"word", fx_word},
    {"cache_stats", fx_cache_stats},
};
static const size_t N_FIXTURES = sizeof(FIXTURES) / sizeof(FIXTURES[0]);

static int invoke_forshor(const char *bin, const char *payload, size_t len) {
    int in_p[2];
    if (pipe(in_p) != 0) { perror("pipe"); return 2; }
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 2; }
    if (pid == 0) {
        dup2(in_p[0], STDIN_FILENO);
        close(in_p[0]); close(in_p[1]);
        char *const argv[] = {(char *)bin, NULL};
        execv(bin, argv);
        _exit(127);
    }
    close(in_p[0]);
    size_t off = 0;
    while (off < len) {
        ssize_t w = write(in_p[1], payload + off, len - off);
        if (w < 0) { if (errno == EINTR) continue; close(in_p[1]); return 2; }
        off += (size_t)w;
    }
    close(in_p[1]);
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) return 2;
    return (WIFEXITED(status) && WEXITSTATUS(status) == 0) ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--list") == 0) {
        for (size_t i = 0; i < N_FIXTURES; ++i) printf("%s\n", FIXTURES[i].name);
        return 0;
    }
    if (argc >= 3 && strcmp(argv[1], "--fixture") == 0) {
        for (size_t i = 0; i < N_FIXTURES; ++i) {
            if (strcmp(FIXTURES[i].name, argv[2]) == 0) {
                JsonBuf jb; jb_init(&jb); FIXTURES[i].build(&jb);
                printf("%s\n", jb.buf); jb_free(&jb); return 0;
            }
        }
        fprintf(stderr, "unknown fixture: %s\n", argv[2]);
        return 2;
    }
    JsonBuf all; jb_init(&all);
    for (size_t i = 0; i < N_FIXTURES; ++i) {
        JsonBuf jb; jb_init(&jb); FIXTURES[i].build(&jb);
        jb_raw(&all, jb.buf); jb_raw(&all, "\n"); jb_free(&jb);
    }
    if (argc >= 3 && strcmp(argv[1], "--invoke") == 0) {
        int rc = invoke_forshor(argv[2], all.buf, all.len);
        jb_free(&all);
        return rc;
    }
    fwrite(all.buf, 1, all.len, stdout);
    jb_free(&all);
    return 0;
}
