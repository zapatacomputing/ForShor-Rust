CC ?= cc
CFLAGS ?= -std=c11 -Wall -Wextra -Werror -O2
OUT ?= forshor_entrant

.PHONY: all clean

all: $(OUT)

$(OUT): forshor_entrant.c
	$(CC) $(CFLAGS) -o $(OUT) forshor_entrant.c

clean:
	rm -f $(OUT)
